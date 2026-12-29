module

public import Chemlib.ComputationalChemistry.EquivarianceD
public import Chemlib.ComputationalChemistry.ConfigurationInteraction
public import Chemlib.ComputationalChemistry.ConformationalAveraging
public import Chemlib.ComputationalChemistry.CoupledClusterExponential
public import Chemlib.ComputationalChemistry.DistanceGeometryEmbedding
public import Chemlib.ComputationalChemistry.GraphCanonicalization
public import Chemlib.ComputationalChemistry.NudgedElasticBand
public import Chemlib.ComputationalChemistry.QMMMEnergyPartitioning
public import Chemlib.ComputationalChemistry.VariationalQuantumMonteCarlo
public import Chemlib.Structure.CayleyPrufer
public import Chemlib.Structure.ConfigurationManifold
public import Chemlib.Structure.CoulsonFormula
public import Chemlib.Structure.MatchingPolynomial.Units
public import Chemlib.Structure.Molecular
public import Chemlib.Structure.PolyaEnumeration
public import Chemlib.Structure.WienerIndex
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.Foundations.QuantityBridge

/-! # Molecular structure and computational energy estimates
## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

set_option linter.style.longFileDefValue 800

@[expose] public section

namespace Chemlib.ComputationalChemistry.ComputationalStructureSynthesis

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Chemlib.QuantumChemistry.Operators Chemlib.Structure
open ConfigurationInteraction ConformationalAveraging CoupledClusterExponential
open DistanceGeometryEmbedding GraphCanonicalization NudgedElasticBand QMMMEnergyPartitioning
open CayleyPrufer ConfigurationManifold CoulsonFormula MatchingPolynomial Molecular
open PolyaEnumeration WienerIndex SimpleGraph AdjacencySpectrum

/-- A fixed-node calculation exceeds or equals the certified bound when the matrix ground
energy is realized by a nonzero trial vector in the physical domain. -/
theorem fixed_node_bound {Q F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [QuantumHamiltonianSystem Q F] (q : Q)
    (v : (QuantumHamiltonianSystem.op q).domain) (hv : v.val ≠ 0)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hh : H.IsHermitian) {N : Set ι} (hf : ∃ i, i ∉ N)
    (h : QuantumHamiltonianSystem.rayleigh q v = VariationalQuantumMonteCarlo.groundEnergy hh) :
    QuantumHamiltonianSystem.energyLowerBound q ≤
      VariationalQuantumMonteCarlo.fixedNodeEnergy H N :=
  (QuantumHamiltonianSystem.rayleigh_lower_bound q v hv).trans
    (h.trans_le (VariationalQuantumMonteCarlo.fixedNode_upper_bound hh hf))

/-- A calibrated CISD Rayleigh value exceeds or equals the certified bound in SI coordinates. -/
theorem cisd_bound {Q F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [QuantumHamiltonianSystem Q F] (q : Q)
    (v : (QuantumHamiltonianSystem.op q).domain) (hv : v.val ≠ 0)
    (scale : Quantity Energy) (g : ℝ) (hg : 0 ≤ g)
    (hc : (cisdMatrix g).IsHermitian)
    (h : QuantumHamiltonianSystem.rayleigh q v = ground hc * scale.value) :
    QuantumHamiltonianSystem.energyLowerBound q ≤ -(Real.sqrt 2 * g) * scale.value := by
  rw [cisd_ground g hg] at h
  exact (QuantumHamiltonianSystem.rayleigh_lower_bound q v hv).trans_eq h

/-- For two identical fragments calibrated to the same monomer, the additive cluster
energy is strictly below the truncated CI dimer energy at positive coupling. -/
theorem fragment_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A : Op ι) (ha : IsNilpotent A) (r : ι) (g : ℝ) (hg : 0 < g)
    (hf : (fragment g).IsHermitian) (hc : (cisdMatrix g).IsHermitian)
    (h : energy H A r = ground hf) :
    energy (fragmentSum H H) (fragmentSum A A) (r, r) < ground hc := by
  rw [fragment_energy_additive H H ha ha, h]
  exact cisd_not_size_consistent g hg

/-- Matched boundary terms give identical conformational averages for subtractive
and additive hybrid energies, even with conformer-dependent quantum terms. -/
theorem hybrid_shift {ι Q M B : Type*} [Fintype ι] [Fintype Q] [Fintype M] [Fintype B]
    (low : Q ⊕ (M ⊕ B) → ℝ) (qm : ι → Q → ℝ) (cross : B → ℝ)
    (h : ∀ b, low (.inr (.inr b)) = cross b) (O : ι → ℝ)
    (hne : Nonempty ι) (kT offset : ℝ) (ht : 0 < kT) :
    average O (fun i => subtractiveEnergy low (qm i) (fun j => low (.inl j)) + offset) kT =
      average O (fun i => additiveEnergy (qm i) (fun j => low (.inr (.inl j))) cross) kT := by
  simp only [schemes_equal_of_matched_terms low _ cross h]
  exact average_shift _ _ _ _ hne ht

/-- A full turn of a torsional band leaves the sampled barrier unchanged. -/
theorem torsion_barrier {m : ℕ} (v : ℝ) (n : ℕ) (x : Fin (m + 1) → ℝ)
    (c : Fin (m + 1)) (hc : ∀ i, (torsion v n).energy (x i) ≤ (torsion v n).energy (x c)) :
    Finset.univ.sup' Finset.univ_nonempty (fun i =>
      (torsion v n).energy (x i + 2 * Real.pi) - (torsion v n).energy (x 0 + 2 * Real.pi)) =
      (torsion v n).energy (x c) - (torsion v n).energy (x 0) := by
  simp only [torsion_periodic v n _]
  exact sampled_activation_barrier _ x c hc

/-- A colour-dependent coordinate assignment has the same anchored Gram matrix
after a molecular automorphism, with rank bounded by the embedding dimension. -/
theorem relabel_embedding {n : ℕ} (G : Molecule (Fin n)) (e : Iso G G)
    (p : Fin n → Point) (o : Fin n) (k : ℕ)
    (h : ∀ i j, (i, j) ∈ colours G k → p i = p j) :
    anchoredGram (distances (p ∘ e.toEquiv)) o = anchoredGram (distances p) o ∧
      (anchoredGram (distances (p ∘ e.toEquiv)) o).rank ≤ 3 := by
  have he : p ∘ e.toEquiv = p := funext fun i => (h i _ (automorphism_same_colour G e k i)).symm
  rw [he]
  refine ⟨rfl, ?_⟩
  rw [anchoredGram_distances]
  exact gram_rank_le_three _

attribute [local instance] Classical.propDecidable

/-- Hydrogen cycles of a methane ligand permutation account for its full hydrogen count. -/
theorem methane_cycles (p : Equiv.Perm (Fin 4)) :
    ∑ q, cycleLength p q =
      ChemicalGraph.composition (tetrahedralCarbon (fun _ => 1)).mol 1 := by
  rw [sum_cycleLengths, Fintype.card_fin]
  exact methane.2.1.symm

/-- The squared total degree of a labelled tree is bounded by four times its Wiener index. -/
theorem tree_distance_bound {n : ℕ} (T : LabelledTree n) :
    (∑ v, T.val.degree v) ^ 2 ≤ 4 * wienerIndex T.val := by
  have h := (tree_bounds T.val T.property).1
  rw [Fintype.card_fin] at h
  rw [tree_degree_sum, mul_pow]
  exact Nat.mul_le_mul_left 4 h

/-- The matching-root sum of the four-site chain gives its Coulson energy in any units. -/
theorem path_binding (u : UnitScale) (β : Quantity Energy) :
    toUnits u (resonanceEnergy (pathGraph 4) β) =
      (2 * Real.sqrt 5 - ((matchingPoly (pathGraph 4)).roots.map abs).sum) * toUnits u β := by
  unfold UnitSystems.toUnits
  rw [resonanceEnergy_value, path_four_energy, mul_div_assoc]

/-- A forest has zero resonance correction relative to any energy reference. -/
theorem forest_ratio (u : UnitScale) (β ref : Quantity Energy) (n : ℕ) :
    toUnits u (resonanceEnergy (pathGraph n) β) / toUnits u ref = 0 := by
  rw [← sameDimRatio_in_units, sameDimRatio_value,
    resonanceEnergy_forest _ (isAcyclic_pathGraph n)]
  chemlib_units

section

open EquivarianceD

/-- Averaging the net force over conformers preserves translational balance in every unit. -/
theorem averageNetForce {d : ℕ} {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι]
    [Nonempty ι] (u : UnitScale) {V : ConfigD d N → ℝ} (r : ι → ConfigD d N)
    (inv : IsTranslationInvariantD V) (hd : ∀ j, DifferentiableAt ℝ V (r j))
    (k : Fin d) {kT : ℝ} (ht : 0 < kT) :
    average (fun j => ∑ i, toUnits u (forceQuantity V (r j) i k)) (V ∘ r) kT = 0 := by
  have hz (j : ι) := sum_toUnits_forceD_eq_zero u inv (hd j) k
  simp only [hz]
  exact average_const _ _ _ inferInstance ht

/-- A different origin for each conformer changes neither weights nor force averages. -/
theorem translatedAverageForce {d : ℕ} {N ι : Type*} [Finite N] [DecidableEq N] [Fintype ι]
    (u : UnitScale) {V : ConfigD d N → ℝ} (r : ι → ConfigD d N)
    (inv : IsTranslationInvariantD V) (hd : ∀ j, DifferentiableAt ℝ V (r j))
    (a : ι → Fin d → ℝ) (i : N) (k : Fin d) (kT : ℝ) :
    average (fun j => toUnits u (forceQuantity V (translateD (a j) (r j)) i k))
      (fun j => V (translateD (a j) (r j))) kT =
    average (fun j => toUnits u (forceQuantity V (r j) i k)) (V ∘ r) kT := by
  have hf (j : ι) := toUnits_forceD_translate u inv (hd j) (a j) i k
  have he (j : ι) := inv (a j) (r j)
  simp only [hf, he, Function.comp_def]

end

section

open QuantumHamiltonianSystem

variable {Q : Type*} {S H : Q → Type*} [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
    [∀ q, QuantumHamiltonianSystem (S q) (H q)] (system : ∀ q, S q)

/-- Reversing a sector change negates the variational gap. -/
theorem reverseGap (a b : Q) :
    ionizationGap (system b) (system a) = -ionizationGap (system a) (system b) := by
  rw [ionizationGap, ionizationGap, neg_sub]

/-- An intermediate charge sector cancels in a two-step ionization energy. -/
theorem successiveGap (a b c : Q) :
    ionizationGap (system a) (system b) + ionizationGap (system b) (system c) =
      ionizationGap (system a) (system c) := by
  unfold ionizationGap
  rw [add_comm, sub_add_sub_cancel]

/-- Positive ionization energy means strict ordering of the two variational infima. -/
theorem positiveGap (a b : Q) :
    0 < ionizationGap (system a) (system b) ↔ sectorEnergy (system a) < sectorEnergy (system b) :=
  sub_pos

/-- A neutral trial below the ionic form bound certifies a positive gap. -/
theorem boundIonization (a b : Q) (x : (op (system a)).domain) (y : (op (system b)).domain)
    (hx : x.val ≠ 0) (hy : ‖y.val‖ = 1)
    (h : rayleigh (system a) x < energyLowerBound (system b)) :
    0 < ionizationGap (system a) (system b) := by
  apply (positiveGap system a b).mpr
  exact lt_of_le_of_lt (sectorEnergy_le_rayleigh (system a) x hx)
    (lt_of_lt_of_le (show (⟨rayleigh (system a) x⟩ : Quantity Energy) <
      ⟨energyLowerBound (system b)⟩ from h) (energyLowerBound_le_sectorEnergy (system b) y hy))

end

section

open QuantumHamiltonianSystem

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [QuantumHamiltonianSystem Q H]
variable {ι : Type*} [Fintype ι] [Nonempty ι] (q : Q)
    (v : ι → (op q).domain) (hv : ∀ i, (v i).val ≠ 0)

include hv in
/-- Any Boltzmann average of trial energies lies above the variational infimum. -/
theorem averageTrialBound (E : ι → ℝ) {kT : ℝ} (ht : 0 < kT) :
    (sectorEnergy q).value ≤
      average (fun i => rayleigh q (v i)) E kT := by
  let f := fun i => rayleigh q (v i)
  have hl : ∀ i, (sectorEnergy q).value ≤ f i :=
    fun i => sectorEnergy_le_rayleigh q (v i) (hv i)
  exact (average_bounds (E := E) (M := Finset.univ.sup' Finset.univ_nonempty f)
    inferInstance hl
    (fun i => Finset.le_sup' f (Finset.mem_univ i)) ht).1

include hv in
/-- The trial partition sum cannot exceed the degeneracy times the ground-state weight. -/
theorem trialPartitionBound {kT : ℝ} (ht : 0 < kT) :
    partition (fun i => rayleigh q (v i)) kT ≤
      Fintype.card ι * Real.exp (-(sectorEnergy q).value / kT) := by
  have h := partition_antitone (E := fun _ : ι => (sectorEnergy q).value)
    (E' := fun i => rayleigh q (v i)) ht
    (fun i => sectorEnergy_le_rayleigh q (v i) (hv i))
  exact h.trans (partition_le_card_mul ht (i₀ := Classical.arbitrary ι) (fun _ => le_rfl))

include hv in
/-- The entropy correction bounds how far a finite trial free energy can fall below the infimum. -/
theorem trialFreeEnergyBound {kT : ℝ} (ht : 0 < kT) :
    (sectorEnergy q).value - kT * Real.log (Fintype.card ι) ≤
      freeEnergy (fun i => rayleigh q (v i)) kT := by
  let f := fun i => rayleigh q (v i)
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have h : (sectorEnergy q).value ≤ f i :=
    sectorEnergy_le_rayleigh q (v i) (hv i)
  exact (sub_le_sub h le_rfl).trans
    (freeEnergy_ge_min (E := f) ht inferInstance (i₀ := i) fun j => hi j (Finset.mem_univ j))

end

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.ComputationalChemistry.ComputationalStructureSynthesis

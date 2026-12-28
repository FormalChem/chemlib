/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib

/-!
# Core API regression checks

The examples below keep the public names used by the v0.31--v0.34 clients
available through the root facade.
-/

open Chemlib
open Chemlib.Foundations
open Chemlib.Foundations.Premises

#check Chemlib.Dynamics.PicardPositiveFlow.global_exists
#check Chemlib.Dynamics.SobolevWeakPDE.multiplier
#check Chemlib.QuantumChemistry.Operators.coulombSobolev_bound
#check Chemlib.QuantumChemistry.Operators.freeLaplacianAction
#check Chemlib.QuantumChemistry.MolecularPointGroupL2.PointGroup
#check Chemlib.Thermodynamics.GibbsConvexHull.lowerConvexEnvelope
#check Chemlib.Dynamics.DynamicalFlow
#check Chemlib.Structure.MolecularStructure
#check Chemlib.QuantumChemistry.Operators.symmetric_eigenvalue_im
#check Chemlib.Foundations.UnitSystems.toUnits
#check Chemlib.Foundations.Premises.PositiveTemperature
#check Chemlib.Meta.FormalizationMeta.isDeclaredNonPending
#check Chemlib.Thermodynamics.ClausiusInequality.Temperature.toPositiveTemperature
#check Chemlib.Thermodynamics.ClausiusInequality.Temperature.ofPositiveTemperature

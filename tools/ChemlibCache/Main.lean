module

public import Lean

@[expose] public section

open System

def usage : String :=
  "Usage: lake exe chemlib-cache <command> [options]\n\n" ++
  "Commands:\n" ++
  "  get [options]     Download, verify, and install prebuilt Chemlib artifacts\n" ++
  "  verify [options]  Verify a release archive without installing\n\n" ++
  "Options are forwarded to scripts/get_cache.py: --tag, --from-dir, --repo,\n" ++
  "--repo-slug, --allow-sha-mismatch. The chemlib package directory is selected\n" ++
  "automatically and passed as --repo unless --repo is supplied."

/-- Resolve the chemlib package root: the current directory when invoked inside
chemlib itself, otherwise the Lake package checkout. -/
def resolveRoot : IO String := do
  let localScript := System.FilePath.mk "scripts/get_cache.py"
  if (← localScript.pathExists) then
    pure "."
  else
    pure ".lake/packages/chemlib"

def hasRepoFlag (args : List String) : Bool :=
  args.any fun arg => arg == "--repo" || arg.startsWith "--repo="

def run (root : String) (verifyOnly : Bool) (rest : List String) : IO UInt32 := do
  let script :=
    if root == "." then "scripts/get_cache.py"
    else root ++ "/scripts/get_cache.py"
  let mut forwarded : Array String := #["-B", script]
  if verifyOnly then
    forwarded := forwarded.push "--verify-only"
  unless hasRepoFlag rest do
    forwarded := forwarded ++ #["--repo", root]
  forwarded := forwarded ++ rest.toArray
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := forwarded
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln usage
    pure 2
  | ["--help"] | ["-h"] | ["help"] =>
    IO.println usage
    pure 0
  | "get" :: rest =>
    let root ← resolveRoot
    run root false rest
  | "verify" :: rest =>
    let root ← resolveRoot
    run root true rest
  | command :: _ =>
    IO.eprintln s!"chemlib-cache: unknown command '{command}'\n{usage}"
    pure 2

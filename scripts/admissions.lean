import Lean
import ExoticS4.Main
import ExoticS4.Lib.Gluing.Khovanov
import ExoticS4.Paper.Characters.External
import ExoticS4.Paper.Characters.PinProjectiveTests
import ExoticS4.Paper.Characters.MarkingTestFields
import ExoticS4.Paper.PlanarHom.TensorModel
import ExoticS4.Lib.Movie.SphericalLasagna

/- Keep this a legacy import file so Lean loads imported proof bodies. `collectAxioms` gives
   the same kernel leaves as `#print axioms`. Walking the bodies then locates each `sorryAx`.
   The separate structure walk inventories the work hidden by an admitted constructor. -/

open Lean Elab Command

namespace Admissions

private def moduleOf? (env : Environment) (decl : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? decl
  env.header.moduleNames[idx.toNat]?

private def isProject (env : Environment) (decl : Name) : Bool :=
  (moduleOf? env decl).any (fun m => Name.isPrefixOf `ExoticS4 m)

private def location (decl : Name) : CommandElabM String := do
  let some m := moduleOf? (← getEnv) decl | return "-"
  let path := "/".intercalate (m.toString.splitOn ".") ++ ".lean"
  let some range ← findDeclarationRanges? decl | return path
  return s!"{path}:{range.selectionRange.pos.line}"

private def ordered (names : NameSet) : Array Name :=
  names.toArray.qsort Name.lt

/-- When a dependency's axiom summary contains `sorryAx`, keep walking until the expressions
    that contain it are found. Other dependencies cannot contribute a direct use of `sorryAx`. -/
private def sorrySites (root : Name) : CommandElabM NameSet := do
  let env ← getEnv
  let mut pending := #[root]
  let mut visited : NameSet := {}
  let mut sites : NameSet := {}
  while let some decl := pending.back? do
    pending := pending.pop
    if decl == ``sorryAx || visited.contains decl then continue
    visited := visited.insert decl
    unless (← collectAxioms decl).contains ``sorryAx do continue
    let some info := env.find? decl | throwError "missing declaration {decl}"
    let deps := info.getUsedConstantsAsSet
    if deps.contains ``sorryAx then
      sites := sites.insert decl
    pending := pending ++ deps.toArray
  return sites

private def audit (root : Name) : CommandElabM Unit := do
  let axioms ← collectAxioms root
  for ax in axioms do
    IO.println s!"axiom\t{root}\t{ax}\t{← location ax}"
  let sites ← sorrySites root
  if axioms.contains ``sorryAx && sites.isEmpty then
    throwError "could not locate sorryAx for {root}"
  for site in ordered sites do
    IO.println s!"sorry\t{root}\t{site}\t{← location site}"

/-- Record project declaration references in the elaborated headline. -/
private def projectReferences (root : Name) : CommandElabM NameSet := do
  let env ← getEnv
  let mut pending := #[root]
  let mut seen : NameSet := {}
  while let some decl := pending.back? do
    pending := pending.pop
    if seen.contains decl || !isProject env decl then continue
    seen := seen.insert decl
    let some info := env.find? decl | throwError "missing declaration {decl}"
    pending := pending ++ info.getUsedConstantsAsSet.toArray
  return seen

/-- Recursively traverse project records in the constructor telescope, including records under
    function types, parent records and project-defined type aliases. Stop at library types and
    at the bodies of proofs. Keep ordinary interfaces such as `DGCat` in the inventory. -/
private def structures (roots : Array Name) : CommandElabM NameSet := do
  let env ← getEnv
  let mut pending := roots
  let mut visited : NameSet := {}
  let mut records : NameSet := {}
  while let some decl := pending.back? do
    pending := pending.pop
    if visited.contains decl || !isProject env decl then continue
    visited := visited.insert decl
    let some info := env.find? decl | throwError "missing declaration {decl}"
    pending := pending ++ info.type.getUsedConstants
    match info with
    | .inductInfo ind =>
      if isStructure env decl then records := records.insert decl
      pending := pending ++ ind.ctors.toArray
    | .defnInfo defn =>
      if defn.type.getForallBody.isSort then
        pending := pending ++ defn.value.getUsedConstants
    | _ => pure ()
  return records

set_option maxHeartbeats 0 in
run_cmd do
  for root in #[``ExoticS4.smooth_poincare_dimension_four_false,
      ``ExoticS4.exists_detectionSetup, ``ExoticS4.exists_derivedGluingTheory,
      ``ExoticS4.exists_annularComparison, ``ExoticS4.exists_annularTheory,
      ``ExoticS4.Characters.External.matchingSurface_not_uniruled,
      ``ExoticS4.Characters.External.zariski_dense_SL2,
      ``ExoticS4.Characters.Marking.card_pin_tests_of_curve_count,
      ``ExoticS4.Characters.Marking.exists_pin_projective_prescriptions,
      ``ExoticS4.Characters.External.longitude_trace_ne,
      ``ExoticS4.Characters.DoubleTwist.rational_constant,
      ``ExoticS4.GComplex.BrundanStroppelBound,
      ``ExoticS4.Movie.SphericalCobordism.ballEquiv_glue,
      ``ExoticS4.Movie.SphericalCobordism.glue_mk_of_substitution,
      ``ExoticS4.Skein.ballEquiv,
      ``ExoticS4.LasagnaTheory.sphere_rank, ``ExoticS4.LasagnaTheory.invariance,
      ``ExoticS4.KnotBarSphere.homotopyEquiv_sphere,
      ``ExoticS4.DerivedGluingTheory.ofKhovanov, ``ExoticS4.DiskBallEvaluator.markingOfKhovanov,
      ``ExoticS4.DetectionSetup.torus_detection,
      ``ExoticS4.DetectionSetup.rational_torusPairs_linearIndependent,
      ``ExoticS4.DetectionSetup.isEmpty_diffeo] do
    audit root
    IO.println s!"root\t{root}\t{← location root}"
  let main ← structures #[``ExoticS4.exists_detectionSetup]
  let supporting ← structures #[``ExoticS4.PlanarHom.CutComplexTensorModel,
    ``ExoticS4.AnnularCutModel, ``ExoticS4.Movie.SphericalCobordism,
    ``ExoticS4.DerivedGluingTheory.ofKhovanov, ``ExoticS4.DiskBallEvaluator.markingOfKhovanov]
  let referenced ← projectReferences ``ExoticS4.smooth_poincare_dimension_four_false
  let env ← getEnv
  for record in ordered (main ++ supporting) do
    let scope := if main.contains record then "joint" else "paper"
    for field in getStructureFields env record do
      let some info := getFieldInfo? env record field | throwError "missing field {record}.{field}"
      let use := if referenced.contains info.projFn then "referenced" else "-"
      IO.println s!"field\t{scope}\t{record}\t{info.projFn}\t{← location info.projFn}\t{use}"

end Admissions

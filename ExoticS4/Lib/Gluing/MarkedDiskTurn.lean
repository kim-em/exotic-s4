module

public import ExoticS4.Lib.Gluing.Theory

/-!
# Detecting a geometric turn on reflected matching generators

The `Generates` field of the disk theory tests right modules. Apply it to the
map of representables at a fixed target. Reflection exchanges the two ends,
so the second application of generation may again use right modules. This
isolates the geometric inputs required to assemble the dg shadow in F 1539–1545.
-/

@[expose] public noncomputable section

namespace ExoticS4.CoherentDiskAlgebra

open DGCat

variable {k : Type} [Field k] (T : Gl2DiskTheory k) {m : ℕ}

/-- The geometric turn is quasi-fully faithful exactly when the comparison
out of each matching, with the target free, is a quasi-isomorphism
(F 1257–1267, 1539–1545). -/
theorem turn_ff_iff_matching_sources (F : DGFunctor (T.disk m) (T.disk m)) :
    F.IsQuasiFullyFaithful ↔ ∀ (a : Matching m) y, (F.map (T.web a) y).QuasiIso :=
  ⟨fun h a => h (T.web a), fun h x y =>
    T.generate m _ _ (F.coyonedaMap y) (fun _ ⟨a, ha⟩ => ha ▸ h a y) x⟩

/-- Reflected source and target readings of a marked Hom with one matching
end (F 1515–1538, 1543–1545). The square is on all cohomology classes,
so the braids identifying endpoints may have contractible summands. -/
structure ReflectedMatchingReadings (F : DGFunctor (T.disk m) (T.disk m)) where
  /-- The reflected free end in the straightened frame. -/
  reflect : (T.disk m).Obj → (T.disk m).Obj
  /-- The matching at the other end after reflection and product-end transport. -/
  matching : Matching m → Matching m
  /-- Read the Hom with its two ends exchanged before turning. -/
  before (a : Matching m) (y : (T.disk m).Obj) :
    ((T.disk m).Hom (T.web a) y).H ≃ₗ[k] ((T.disk m).Hom (reflect y) (T.web (matching a))).H
  /-- The same reflected reading at the actual turned objects. -/
  afterTurn (a : Matching m) (y : (T.disk m).Obj) :
    ((T.disk m).Hom (F.obj (T.web a)) (F.obj y)).H ≃ₗ[k]
      ((T.disk m).Hom (F.obj (reflect y)) (F.obj (T.web (matching a)))).H
  /-- The rotated cylinder commutes with the two prescribed readings. -/
  square (a : Matching m) (y : (T.disk m).Obj) (z : ((T.disk m).Hom (T.web a) y).H) :
    afterTurn a y ((F.map (T.web a) y).mapH z) =
      (F.map (reflect y) (T.web (matching a))).mapH (before a y z)

/-- Two applications of matching generation suffice once the independent
reflected squares have been evaluated (F 1466–1491, 1539–1545). -/
theorem turn_ff_of_reflected_matchings (F : DGFunctor (T.disk m) (T.disk m))
    (r : ReflectedMatchingReadings T F)
    (tested : ∀ a b : Matching m, (F.map (T.web a) (T.web b)).QuasiIso) :
    F.IsQuasiFullyFaithful := by
  have targetMatch (b : Matching m) (x : (T.disk m).Obj) : (F.map x (T.web b)).QuasiIso :=
    T.generate m _ _ (F.coyonedaMap (T.web b)) (fun _ ⟨a, ha⟩ => ha ▸ tested a b) x
  apply (turn_ff_iff_matching_sources T F).mpr
  intro a y
  let e := ((r.before a y).trans (LinearEquiv.ofBijective _ (targetMatch (r.matching a)
    (r.reflect y)))).trans (r.afterTurn a y).symm
  have eqv (z : ((T.disk m).Hom (T.web a) y).H) : (F.map (T.web a) y).mapH z = e z :=
    (r.afterTurn a y).injective ((r.square a y z).trans ((r.afterTurn a y).apply_symm_apply _).symm)
  change Function.Bijective (F.map (T.web a) y).mapH
  rw [funext eqv]
  exact e.bijective

/-- Conditional assembly of the dg shadow in F 1539–1545. The caller supplies
the geometric dg turn, its reflected marked readings, and only the matching
pair tests. The `turn_ff` field at arbitrary perfect inputs follows. -/
def ofReflectedMatchings (turn : ∀ m, DGFunctor (T.disk m) (T.disk m))
    (reading : ∀ m, ReflectedMatchingReadings T (turn m))
    (tested : ∀ m (a b : Matching m), ((turn m).map (T.web a) (T.web b)).QuasiIso) :
    CoherentDiskAlgebra k T where
  turn := turn
  turn_ff m := turn_ff_of_reflected_matchings T (turn m) (reading m) (tested m)

end ExoticS4.CoherentDiskAlgebra

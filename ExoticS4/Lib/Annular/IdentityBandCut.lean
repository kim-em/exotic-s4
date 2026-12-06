module

public import ExoticS4.Lib.Strict.GluedHom

/-!
# The cut of two identity bands

The strict self-gluing model has cyclic coefficient `Hom(1ₚ ⋆ a, b ⋆ 1_q)` for
parallel cores cut at product collars (X l.1752–1759 and F l.262–266). The
horizontal unit laws identify this coefficient, with both actions, with the
diagonal bimodule `Hom(a,b)` of the disk band category. Thus the two full
cyclic complexes agree by functoriality in the bimodule.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] (A : DGBicat k)

/-- The self-glued object obtained by closing the identity band on a configuration. -/
def identityClosure (p : A.Conf) : Σ q : A.Conf, (A.tautologicalBimodule.Cat q q).Obj :=
  ⟨p, A.idObj p⟩

/-- The cut coefficient for the two closed identity bands. -/
abbrev identityCoefficient (p q : A.Conf) : Bimodule (A.Cat p q) (A.Cat p q) :=
  A.tautologicalBimodule.homBimodule (A.idObj p) (A.idObj q)

/-- Remove the two identity bands using their action on the actual Hom complexes. -/
def identityCoefficientToDiagonal (p q : A.Conf) :
    Bimodule.Hom (A.identityCoefficient p q) (Bimodule.diagonal (A.Cat p q)) where
  app a b := (A.Cat p q).castHom (A.id_mul a) (A.mul_id b)
  natural_right a b d x f := by
    let whiskered := ((A.hcomp p p q).map (A.idObj p, a) (A.idObj p, b)).f
      ((A.Cat p p).id (A.idObj p) ⊗ₜ[k] f)
    exact (castHom_comp_f (A.Cat p q) (A.id_mul a) (A.id_mul b) (A.mul_id d) x whiskered).trans
      (congrArg (fun y => ((A.Cat p q).comp a b d).f
        (((A.Cat p q).castHom (A.id_mul b) (A.mul_id d)).f x ⊗ₜ[k] y)) (A.id_hcomp a b f))
  natural_left a b d g x := by
    let whiskered := ((A.hcomp p q q).map (b, A.idObj q) (d, A.idObj q)).f
      (g ⊗ₜ[k] (A.Cat q q).id (A.idObj q))
    exact (castHom_comp_f (A.Cat p q) (A.id_mul a) (A.mul_id b) (A.mul_id d) whiskered x).trans
      (congrArg (fun y => ((A.Cat p q).comp a b d).f
        (y ⊗ₜ[k] ((A.Cat p q).castHom (A.id_mul a) (A.mul_id b)).f x)) (A.hcomp_id b d g))

private theorem castHom_leftInverse (C : DGCat k) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') :
    Function.LeftInverse (C.castHom ha.symm hb.symm).f (C.castHom ha hb).f := by
  subst ha
  subst hb
  exact fun _ => rfl

/-- Reinsert the identity bands. Naturality follows by cancelling the removal map. -/
def diagonalToIdentityCoefficient (p q : A.Conf) :
    Bimodule.Hom (Bimodule.diagonal (A.Cat p q)) (A.identityCoefficient p q) where
  app a b := (A.Cat p q).castHom (A.id_mul a).symm (A.mul_id b).symm
  natural_right a b d x f := by
    let φ := A.identityCoefficientToDiagonal p q
    have ha : Function.LeftInverse ((A.Cat p q).castHom (A.id_mul a).symm (A.mul_id d).symm).f
        (φ.app a d).f := castHom_leftInverse _ _ _
    have hinv (c : (A.Cat p q).Obj) :
        Function.RightInverse ((A.Cat p q).castHom (A.id_mul c).symm (A.mul_id d).symm).f
          (φ.app c d).f := castHom_leftInverse _ (A.id_mul c).symm (A.mul_id d).symm
    apply ha.injective
    refine (hinv a _).trans ?_
    symm
    refine (φ.natural_right a b d _ f).trans ?_
    exact congrArg (fun u => (((Bimodule.diagonal (A.Cat p q)).right d).act a b).f
      (u ⊗ₜ[k] f)) (hinv b x)
  natural_left a b d g x := by
    let φ := A.identityCoefficientToDiagonal p q
    have hd : Function.LeftInverse ((A.Cat p q).castHom (A.id_mul a).symm (A.mul_id d).symm).f
        (φ.app a d).f := castHom_leftInverse _ _ _
    have hinv (c : (A.Cat p q).Obj) :
        Function.RightInverse ((A.Cat p q).castHom (A.id_mul a).symm (A.mul_id c).symm).f
          (φ.app a c).f := castHom_leftInverse _ (A.id_mul a).symm (A.mul_id c).symm
    apply hd.injective
    refine (hinv d _).trans ?_
    symm
    refine (φ.natural_left a b d g _).trans ?_
    exact congrArg (fun u => ((Bimodule.diagonal (A.Cat p q)).act a b d).f
      (g ⊗ₜ[k] u)) (hinv b x)

private theorem bimoduleHom_ext {C : DGCat k} {P Q : Bimodule C C} {φ ψ : Bimodule.Hom P Q}
    (h : ∀ a b, φ.app a b = ψ.app a b) : φ = ψ := by
  cases φ with
  | mk f h₁ h₂ =>
    cases ψ with
    | mk g h₃ h₄ =>
      have hfg : f = g := funext fun a => funext fun b => h a b
      cases hfg
      rfl

/-- Removing the units and putting them back is the identity of the cut coefficient. -/
theorem diagonalToIdentityCoefficient_comp (p q : A.Conf) :
    (A.diagonalToIdentityCoefficient p q).comp (A.identityCoefficientToDiagonal p q) =
      Bimodule.Hom.id (A.identityCoefficient p q) := by
  apply bimoduleHom_ext
  intro a b
  apply GComplex.Hom.ext
  exact LinearMap.ext (castHom_leftInverse (A.Cat p q) (A.id_mul a) (A.mul_id b))

/-- Inserting and removing the units is the identity of the disk coefficient. -/
theorem identityCoefficientToDiagonal_comp (p q : A.Conf) :
    (A.identityCoefficientToDiagonal p q).comp (A.diagonalToIdentityCoefficient p q) =
      Bimodule.Hom.id (Bimodule.diagonal (A.Cat p q)) := by
  apply bimoduleHom_ext
  intro a b
  apply GComplex.Hom.ext
  exact LinearMap.ext (castHom_leftInverse (A.Cat p q) (A.id_mul a).symm (A.mul_id b).symm)

/-- The Hom of two closed identity bands maps to the normalized disk Hochschild complex
(X l.1752–1756) in the strict collar model. This map includes all bar lengths. -/
def identityTraceMap (p q : A.Conf) :
    GComplex.Hom
      (traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q))
      (Trace.complex (Bimodule.diagonal (A.Cat p q))) :=
  Trace.mapHom (A.identityCoefficientToDiagonal p q)

/-- The inverse cut comparison, retaining the two product collars. -/
def identityTraceInv (p q : A.Conf) :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (A.Cat p q)))
      (traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q)) :=
  Trace.mapHom (A.diagonalToIdentityCoefficient p q)

/-- The cut comparison is split on the collar Hom complex. -/
theorem identityTraceInv_comp (p q : A.Conf) :
    (A.identityTraceInv p q).comp (A.identityTraceMap p q) = GComplex.Hom.id _ := by
  unfold identityTraceInv identityTraceMap
  rw [← Trace.mapHom_comp, diagonalToIdentityCoefficient_comp]
  exact Trace.mapHom_id (P := A.identityCoefficient p q)

/-- The cut comparison is split on the disk Hochschild complex. -/
theorem identityTraceMap_comp (p q : A.Conf) :
    (A.identityTraceMap p q).comp (A.identityTraceInv p q) = GComplex.Hom.id _ := by
  unfold identityTraceInv identityTraceMap
  rw [← Trace.mapHom_comp, identityCoefficientToDiagonal_comp, Trace.mapHom_id]

/-- The strict collar comparison identifies the full bigraded Hom cohomology of the
identity-band closures with disk Hochschild cohomology (X l.1752–1756). -/
theorem identityTraceMap_quasiIso (p q : A.Conf) : (A.identityTraceMap p q).QuasiIso := by
  have hl : Function.LeftInverse (A.identityTraceInv p q).mapH (A.identityTraceMap p q).mapH :=
    fun x => ((GComplex.Hom.mapH_comp _ _ x).symm.trans
      (congrArg (fun f => GComplex.Hom.mapH f x) (A.identityTraceInv_comp p q))).trans
      (GComplex.Hom.mapH_id _ x)
  have hr : Function.RightInverse (A.identityTraceInv p q).mapH (A.identityTraceMap p q).mapH :=
    fun x => ((GComplex.Hom.mapH_comp _ _ x).symm.trans
      (congrArg (fun f => GComplex.Hom.mapH f x) (A.identityTraceMap_comp p q))).trans
      (GComplex.Hom.mapH_id _ x)
  exact ⟨hl.injective, hr.surjective⟩

open Classical in
/-- At length zero the cut comparison removes the two units from the inserted
diagonal coefficient (X l.1757–1760). -/
theorem identityTraceMap_insert (p q : A.Conf) (a : (A.Cat p q).Obj)
    (x : ((A.identityCoefficient p q).obj a a).V) :
    (A.identityTraceMap p q).f (Trace.insertZero (A.identityCoefficient p q) a x) =
      Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a
        (((A.Cat p q).castHom (A.id_mul a) (A.mul_id a)).f x) := by
  let φ := A.identityCoefficientToDiagonal p q
  change Trace.map φ (Trace.insertZero (A.identityCoefficient p q) a x) = _
  simp only [Trace.insertZero, LinearMap.comp_apply, Trace.map, DirectSum.lmap_lof, Trace.layerMap]
  exact congrArg (DirectSum.lof k ℕ (Trace.Layer (Bimodule.diagonal (A.Cat p q))) 0)
    (DirectSum.lmap_lof (fun b => Trace.tailMap φ b 0 b) a x)

/-- The identity with its two unit collars maps to the named disk identity
(X l.1758 and 4342–4343). -/
theorem identityTraceMap_insert_id (p q : A.Conf) (a : (A.Cat p q).Obj) :
    (A.identityTraceMap p q).f (Trace.insertZero (A.identityCoefficient p q) a
      (((A.diagonalToIdentityCoefficient p q).app a a).f ((A.Cat p q).id a))) =
      Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a ((A.Cat p q).id a) :=
  (A.identityTraceMap_insert p q a _).trans (congrArg (Trace.insertZero _ a)
    (castHom_leftInverse (A.Cat p q) (A.id_mul a).symm (A.mul_id a).symm ((A.Cat p q).id a)))

end ExoticS4.Strict.DGBicat

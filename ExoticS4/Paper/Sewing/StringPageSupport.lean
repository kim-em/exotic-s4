import ExoticS4.Paper.Sewing.FactorInsertions

/-!
# Exterior support of the fixed strings on the first length page

The Künneth classes of all ordered object strings span the internal cohomology
of each length layer (F l.3017–3019). When the inclusions are exterior-linear,
the support of that layer is the union of the supports of the strings.
-/

namespace ExoticS4.MarkedInitialSewing

open DGCat
open scoped DirectSum

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (S : MarkedInitialSewing Y P) (m : ℕ)

/-- In every length, the marked fixed-string subspaces span the entire first
page. Both caps and all suspended arrow positions occur in the ordered words. -/
theorem iSup_stringTerm_eq_top :
    (⨆ a : Fin (m + 1) → S.localized.Obj, S.stringTerm a) = ⊤ := by
  let U := ⨆ a : Fin (m + 1) → S.localized.Obj, S.stringTerm a
  let e := barLayerCohomology S.pos S.neg m
  have hz : U.mkQ.comp e.toLinearMap = 0 := by
    apply layerW_ext
    intro c u t
    let ins := layerGen S.pos.cohomology (barT S.neg.cohomology m) c u
    have ht : (U.mkQ.comp e.toLinearMap).comp ins = 0 := by
      apply stringTail_ext S.neg c
      intro b x z
      let a : Fin (m + 1) → S.localized.Obj := Fin.cons c b
      let w : ∀ i, (S.stringFactorComplex a i).H
        | .positive => u
        | .arrow j => x j
        | .negative => z
      have hw : (S.placedWord a w).val ∈ U :=
        (le_iSup (fun d : Fin (m + 1) → S.localized.Obj => S.stringTerm d) a)
          (S.placedWord a w).property
      rw [S.placedWord_val] at hw
      exact (Submodule.Quotient.mk_eq_zero U).mpr hw
    exact LinearMap.congr_fun ht t
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨z, rfl⟩ := e.surjective v
  exact (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.congr_fun hz z)

variable {A : Type} [CommRing A] [Module A (barLayer S.pos S.neg m).H]
  [∀ a : Fin (m + 1) → S.localized.Obj, Module A (S.stringTerm a)]

/-- With the exterior action on the length layer and compatible actions on its
string subspaces, a prime supports that layer exactly when it supports one string.
The object set and the factor cohomologies may be infinite. -/
theorem mem_support_firstPage_iff_exists_string
    (incl_smul : ∀ (a : Fin (m + 1) → S.localized.Obj) (r : A) (z : S.stringTerm a),
      (r • z).val = r • z.val) (p : PrimeSpectrum A) :
    p ∈ Module.support A (barLayer S.pos S.neg m).H ↔
      ∃ a : Fin (m + 1) → S.localized.Obj, p ∈ Module.support A (S.stringTerm a) := by
  classical
  let incl (a : Fin (m + 1) → S.localized.Obj) :
      S.stringTerm a →ₗ[A] (barLayer S.pos S.neg m).H :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := incl_smul a }
  constructor
  · intro hp
    have hs : Function.Surjective
        (DirectSum.coeLinearMap (fun a : Fin (m + 1) → S.localized.Obj => S.stringTerm a)) := by
      rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap]
      exact S.iSup_stringTerm_eq_top m
    let sum := DirectSum.toModule A _ _ incl
    have hsum : Function.Surjective sum := hs
    exact (mem_support_directSum_iff (fun a : Fin (m + 1) → S.localized.Obj => ↥(S.stringTerm a))
      p).mp
      (Module.support_subset_of_surjective sum hsum hp)
  · rintro ⟨a, ha⟩
    exact Module.support_subset_of_injective (incl a) Subtype.val_injective ha

/-- An exterior prime on the first length page selects both an object string
and a prime of its string ring supporting the two caps and every Hom. The
inclusions and the slot actions are compared on the specified length layer. -/
theorem exists_commonPrime_of_firstPage
    (incl_smul : ∀ (a : Fin (m + 1) → S.localized.Obj) (r : A) (z : S.stringTerm a),
      (r • z).val = r • z.val)
    (V : (Fin (m + 1) → S.localized.Obj) → Type) [∀ a, CommRing (V a)] [∀ a, Algebra A (V a)]
    [∀ a, Module (V a) (S.stringTerm a)] [∀ a, IsScalarTower A (V a) (S.stringTerm a)]
    (rings : (Fin (m + 1) → S.localized.Obj) → StringFactor m → Type)
    [∀ a i, CommRing (rings a i)] [∀ a i, Algebra (rings a i) (V a)]
    [∀ a i, Module (rings a i) (S.stringFactorComplex a i).H]
    [∀ a i, Module (rings a i) (S.stringTerm a)]
    [∀ a i, IsScalarTower (rings a i) (V a) (S.stringTerm a)]
    (actions : ∀ a i, S.SlotAction a i (rings a i)) (p : PrimeSpectrum A)
    (hp : p ∈ Module.support A (barLayer S.pos S.neg m).H) :
    ∃ a : Fin (m + 1) → S.localized.Obj, ∃ q ∈ Module.support (V a) (S.stringTerm a),
      (q.comap (algebraMap A (V a))).asIdeal ≤ p.asIdeal ∧
      ∀ i, q.comap (algebraMap (rings a i) (V a)) ∈
        Module.support (rings a i) (S.stringFactorComplex a i).H := by
  obtain ⟨a, ha⟩ := (S.mem_support_firstPage_iff_exists_string m incl_smul p).mp hp
  exact ⟨a, S.exists_commonPrime_of_stringTerm a (rings a) (actions a) p ha⟩

end ExoticS4.MarkedInitialSewing

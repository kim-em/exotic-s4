import ExoticS4.Lib.Gluing.SignedLayerSupport
import ExoticS4.Paper.Sewing.StringPageSupport

/-!
# A marked string supported by signed exterior coefficients

The strict cap pairing has actual signed chain insertions. To use it for the
localized initial sewing in X l.2023–2028, the model comparison must carry the
exterior action on total cohomology and the length layers.
-/

namespace ExoticS4.MarkedInitialSewing

open DGCat Strict

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {G : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry G} {mark : InitialPageMarking K pin T}
  (S : MarkedInitialSewing Y mark)

/-- A supporting exterior prime selects a finite string in the marked sewing
and supports the strict graded cap pairing. The strict comparison is required
to surject onto total cohomology and to inject each strict length layer into
its marked counterpart, in both cases over the exterior algebra. -/
theorem exists_string_of_signed_model {E C F : DGCat k} (P : Bimodule E C) (Q : Bimodule C F)
    (a : E.Obj) (b : F.Obj) {R : Type} [CommRing R] [Algebra k R]
    [Module R (barTensor (Q.right b) (P.left a)).H]
    [IsScalarTower k R (barTensor (Q.right b) (P.left a)).H]
    [∀ n, Module R (barLayer (Q.right b) (P.left a) n).H]
    [∀ n, IsScalarTower k R (barLayer (Q.right b) (P.left a) n).H]
    [Module R (barTensor (Q.right b).cohomology (P.left a).cohomology).H]
    [IsScalarTower k R (barTensor (Q.right b).cohomology (P.left a).cohomology).H]
    [Module R S.Wini.H] [∀ n, Module R (barLayer S.pos S.neg n).H]
    [∀ n (d : Fin (n + 1) → S.localized.Obj), Module R (S.stringTerm d)]
    (s : Set R) (generate : Algebra.adjoin k s = ⊤)
    (read : ∀ r ∈ s, SignedSweepReading.IsSignedScalar P Q a b r)
    (graded : ∀ r ∈ s, GradedCycleScalar (Q.right b) (P.left a) r)
    (total : (barTensor (Q.right b) (P.left a)).H →ₗ[R] S.Wini.H)
    (htotal : Function.Surjective total)
    (layer : ∀ n, (barLayer (Q.right b) (P.left a) n).H →ₗ[R] (barLayer S.pos S.neg n).H)
    (hlayer : ∀ n, Function.Injective (layer n))
    (incl_smul : ∀ n (d : Fin (n + 1) → S.localized.Obj) (r : R) (z : S.stringTerm d),
      (r • z).val = r • z.val)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R S.Wini.H) :
    (∃ (n : ℕ) (d : Fin (n + 1) → S.localized.Obj), p ∈ Module.support R (S.stringTerm d)) ∧
      p ∈ Module.support R (barTensor (Q.right b).cohomology (P.left a).cohomology).H := by
  obtain ⟨⟨n, hn⟩, hg⟩ := SignedSweepReading.supports_of_signed_generators P Q a b s generate
    read graded p (Module.support_subset_of_surjective total htotal hp)
  exact ⟨⟨n, (S.mem_support_firstPage_iff_exists_string n (incl_smul n) p).mp
    (Module.support_subset_of_injective (layer n) (hlayer n) hn)⟩, hg⟩

end ExoticS4.MarkedInitialSewing

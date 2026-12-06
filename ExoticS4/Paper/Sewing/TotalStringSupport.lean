import ExoticS4.Lib.Homological.DGCat.FirstPageSupport
import ExoticS4.Paper.Sewing.StringPageSupport

/-!
# A supporting object string of the initial sewing

The exterior action is compared with chain lifts preserving bar length in the
ground-field model of the initial sewing (F l.3014–3021, X l.2023–2028).
-/

namespace ExoticS4.MarkedInitialSewing

open DGCat

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (S : MarkedInitialSewing Y P) {A : Type} [CommRing A] [Module A S.Wini.H]
  [∀ m, Module A (barLayer S.pos S.neg m).H]
  [∀ m (a : Fin (m + 1) → S.localized.Obj), Module A (S.stringTerm a)]
  (lift : A → S.Wini.V →ₗ[k] S.Wini.V)
  (hLength : ∀ s, PreservesLengthLinear S.pos S.neg (lift s))
  (hComm : ∀ s x, lift s (S.Wini.d x) = S.Wini.d (lift s x))
  (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
  (hPage : ∀ s m ξ, barPageOneMap S.pos S.neg (lift s) (hLength s) (hComm s) m ξ = s • ξ)
  (incl_smul : ∀ m (a : Fin (m + 1) → S.localized.Obj) (r : A) (z : S.stringTerm a),
    (r • z).val = r • z.val)
  (p : PrimeSpectrum A) (hp : p ∈ Module.support A S.Wini.H)

include hTotal hPage incl_smul hp

/-- Every supporting exterior prime of the initial sewing survives on a single
finite object string when the filtered lifts induce the total and layer actions
and each string inclusion is exterior-linear. -/
theorem exists_support_string_of_Wini :
    ∃ (m : ℕ) (a : Fin (m + 1) → S.localized.Obj), p ∈ Module.support A (S.stringTerm a) := by
  let _ : Module A (barTensor S.pos S.neg).H := inferInstanceAs (Module A S.Wini.H)
  obtain ⟨m, hm⟩ := exists_firstPage_of_mem_bar_support S.pos S.neg p hp lift hLength hComm
    hTotal hPage
  exact ⟨m, (S.mem_support_firstPage_iff_exists_string m (incl_smul m) p).mp hm⟩

/-- Compare the symbol actions on pure words of each string. A supporting
prime of the initial sewing then gives one string prime supporting both caps
and every adjacent Hom, with contraction contained in the given exterior prime. -/
theorem exists_commonPrime_of_Wini
    (V : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → Type)
    [∀ m a, CommRing (V m a)] [∀ m a, Algebra A (V m a)]
    [∀ m a, Module (V m a) (S.stringTerm a)] [∀ m a, IsScalarTower A (V m a) (S.stringTerm a)]
    (rings : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → StringFactor m → Type)
    [∀ m a i, CommRing (rings m a i)] [∀ m a i, Algebra (rings m a i) (V m a)]
    [∀ m a i, Module (rings m a i) (S.stringFactorComplex a i).H]
    [∀ m a i, Module (rings m a i) (S.stringTerm a)]
    [∀ m a i, IsScalarTower (rings m a i) (V m a) (S.stringTerm a)]
    (actions : ∀ m a i, S.SlotAction a i (rings m a i)) :
    ∃ (m : ℕ) (a : Fin (m + 1) → S.localized.Obj), ∃ q ∈ Module.support (V m a) (S.stringTerm a),
      (q.comap (algebraMap A (V m a))).asIdeal ≤ p.asIdeal ∧
      ∀ i, q.comap (algebraMap (rings m a i) (V m a)) ∈
        Module.support (rings m a i) (S.stringFactorComplex a i).H := by
  obtain ⟨m, a, ha⟩ :=
    S.exists_support_string_of_Wini lift hLength hComm hTotal hPage incl_smul p hp
  exact ⟨m, a, S.exists_commonPrime_of_stringTerm a (rings m a) (actions m a) p ha⟩

end ExoticS4.MarkedInitialSewing

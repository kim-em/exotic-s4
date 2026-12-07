module

public import ExoticS4.Paper.SewingWidthSupport
public import ExoticS4.Lib.Algebra.LocalizedSupport
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The open where all positive leading coefficients are units

In RT-F11, round three (X 2223–2243), the deficient site depends on the
old generator. Each test uses the exponent at the new object and reads
that exponent at *both* ends. On a straightened old collar its symbol is
zero by F 2491–2496. Localize the product at the new vertex before taking
a support prime of the fixed-string module.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedInitialSewing

open CategoryTheory

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {A : Type} [CommRing A]

omit [CharZero k] in
/-- The marked polynomial symbol vanishes below the geometric pole bound.
The colour lift of the old tuple supplies balance (F 2485–2496). -/
theorem SignedFaceSymbols.cut_zero_below {cut : Cut K.X} {face : FaceTheory k K.o cut T}
    {geo : SweepFaceGeometry face} {W : SweepTheory k face geo}
    {p : geo.geometry.AdaptedPresentation} (Z : SignedFaceSymbols (K := K) W p A)
    (t : Fin geo.geometry.numCuts) (j : Fin geo.geometry.numColors)
    (band : p.toLiftedPresentation.IdentityBand t) {e : ℤ} (he : e < -(p.width t j : ℤ)) :
    Z.symbol (geo.cutWord t) j e = 0 :=
  have vanishes : W.coefficient p j (geo.cutWord t) e = 0 := Subtype.ext
    ((W.collarReading_class p t j e).symm.trans (W.atCuts.pole_bound p t j band
      (p.toLiftedPresentation.balanced t (by norm_num) (p.transverse t)) e he))
  (congrArg (Z.record j) vanishes).trans (map_zero _)

omit [CharZero k] in
/-- Place the shifted leading arrow in a stage by an exact functor. To invert
it in the earlier-tuple quotient it suffices to place each individual lower
factorization in the old thick subcategory. F 2491–2496 supplies the full
cone and both grading shifts at the chosen presentation (X 2233–2237). -/
theorem placed_leading_isIso {cut : Cut K.X} {face : FaceTheory k K.o cut T}
    {geo : SweepFaceGeometry face} (W : SweepTheory k face geo)
    (p : geo.geometry.AdaptedPresentation) (t : Fin geo.geometry.numCuts)
    (j : Fin geo.geometry.numColors) (band : p.toLiftedPresentation.IdentityBand t)
    (pos : 0 < p.width t j)
    {D : Type*} [Category* D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ d : ℤ, (shiftFunctor D d).Additive] [Pretriangulated D] [IsTriangulated D]
    (place : W.perfectPage.Cat ⥤ D) [place.CommShift ℤ] [place.IsTriangulated]
    (old : ObjectProperty D)
    (lower : ∀ q, p.LowerFactorization q t j →
      Strict.LowerWidth.thick old (place.obj (W.perfectPage.obj (face.obj (geo.link q))))) :
    IsIso ((Strict.LowerWidth.thick old).trW.Q.map
      (place.map (W.perfectPage.leadingArrow geo p t j (W.collarReading p t j)))) :=
  Localization.inverts _ _ _ (Strict.LowerWidth.map_thick_trW place _ old
    (fun _ ⟨q, hq, he⟩ => he ▸ lower q hq) _ (SweepGeometry.leading_of_colorLift W p t j band pos))

/-- The cut is a product of plain framed wires in its chosen collar (F 2491–2496).
Transversality of the central slice alone supplies only the balanced count. -/
def PlainAt (x : S.localized.Obj) : S.WidthSite → Prop
  | .inl (t, _) => (S.presentation x).1.toLiftedPresentation.IdentityBand (S.slotIndex t)
  | .inr ⟨j, t, _⟩ => ((S.presentation x).2 j).toLiftedPresentation.IdentityBand (P.cuffIndex j t)

/-- At a deficient old site the *new* leading exponent has zero old symbol
in any additive reading of the actual signed coefficients (X 2235–2240). -/
theorem SignedFourFaces.old_leading_zero {x y : S.localized.Obj} (Z : SignedFourFaces E B y A)
    (s : S.WidthSite) (band : PlainAt y s) (h : S.widthTuple y s < S.widthTuple x s) :
    Z.collar s (-(S.widthTuple x s : ℤ)) = 0 :=
  have he : -(S.widthTuple x s : ℤ) < -(S.widthTuple y s : ℤ) := by omega
  match s with
  | .inl (t, j) => Z.exterior.cut_zero_below _ j band he
  | .inr ⟨f, t, j⟩ => (Z.page f).cut_zero_below _ j band he

/-- The factor at an inactive site is one, as required for the open in
RT-F11. At a positive site the factor has its actual shifted exponent. -/
def SignedFourFaces.leadingFactor {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    (s : S.WidthSite) : A :=
  if 0 < S.widthTuple x s then Z.collar s (-(S.widthTuple x s : ℤ)) else 1

/-- A locally nilpotent signed end difference on each mixed old/new Hom
makes the product locally nilpotent on that Hom. The deficient collar can
vary with the old generator (F 2482–2496, X 2238–2241). -/
theorem SignedFourFaces.old_product_torsion {old new : S.localized.Obj}
    (Zo : SignedFourFaces E B old A) (Zn : SignedFourFaces E B new A)
    (earlier : S.widthIndex old < S.widthIndex new)
    (V : Type*) [AddCommGroup V] [Module A V]
    (plain : ∀ s, S.widthTuple old s < S.widthTuple new s → PlainAt old s)
    (ends : ∀ s, 0 < S.widthTuple new s → ∀ v : V, ∃ m : ℕ,
      (Zn.collar s (-(S.widthTuple new s : ℤ)) -
        Zo.collar s (-(S.widthTuple new s : ℤ))) ^ m • v = 0)
    (v : V) : ∃ m : ℕ, (∏ s, Zn.leadingFactor s) ^ m • v = 0 :=
  S.widthProduct_torsion earlier Zn.leadingFactor (fun s hs x =>
    let pos := Nat.zero_lt_of_lt hs
    by simpa only [leadingFactor, ite_eq_left pos, Zo.old_leading_zero s (plain s hs) hs,
      sub_zero] using ends s pos x) v

/-- On the product open, every positive signed leading symbol has an inverse,
including at a prime chosen for a particular string (X 2235–2243).
The ungraded vertex ring records the symbols of the shifted arrows. -/
theorem SignedFourFaces.leading_isUnit {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    (U : Type*) [CommRing U] [Algebra A U] [IsLocalization.Away (∏ s, Z.leadingFactor s) U]
    (s : S.WidthSite) (pos : 0 < S.widthTuple x s) :
    IsUnit (algebraMap A U (Z.collar s (-(S.widthTuple x s : ℤ)))) := by
  simpa only [leadingFactor, ite_eq_left pos] using
    (IsLocalization.Away.isUnit_of_dvd (S := U) (x := ∏ t, Z.leadingFactor t)
      (Finset.dvd_prod_of_mem Z.leadingFactor (Finset.mem_univ s)))

/-- At a support prime of the product localization of an incident coefficient,
its contraction supports the original coefficient and excludes every positive
leading symbol simultaneously, with no finite generation assumption
(X 2238–2243, F 3027–3033). -/
theorem SignedFourFaces.product_support {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    {U V N : Type*} [CommRing U] [Algebra A U] [IsLocalization.Away (∏ s, Z.leadingFactor s) U]
    [AddCommGroup V] [Module A V] [AddCommGroup N] [Module A N] [Module U N] [IsScalarTower A U N]
    (f : V →ₗ[A] N) [IsLocalizedModule (Submonoid.powers (∏ s, Z.leadingFactor s)) f]
    (q : PrimeSpectrum U) (hq : q ∈ Module.support U N) :
    q.comap (algebraMap A U) ∈ Module.support A V ∧
      ∀ s, 0 < S.widthTuple x s →
        Z.collar s (-(S.widthTuple x s : ℤ)) ∉ (q.comap (algebraMap A U)).asIdeal :=
  ⟨(mem_support_localized_iff (Submonoid.powers (∏ s, Z.leadingFactor s)) f q).mp hq, fun s hs =>
    Ideal.notMem_of_isUnit q.asIdeal (Z.leading_isUnit U s hs)⟩

end ExoticS4.MarkedInitialSewing

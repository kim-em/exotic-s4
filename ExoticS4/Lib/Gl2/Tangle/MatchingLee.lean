/- Homogeneous detection at the Lee parameter (F l.1341–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDecoder
public import ExoticS4.Lib.Gl2.Tangle.ForgetDegree
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-! # Detecting homogeneous matching morphisms at the Lee parameter -/

@[expose] public noncomputable section

namespace ExoticS4.Gl2

open CategoryTheory Equiv

variable {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]

namespace Pigments

/-- Evaluate both pigment units along a ring homomorphism (F l.1196–1200). -/
def map (P : Pigments R) (f : R →+* S) : Pigments S where
  r b := (P.r b).map f.toMonoidHom
  sq_add_sq := by
    change f (P.r true : R) ^ 2 + f (P.r false : R) ^ 2 = 0
    rw [← map_pow, ← map_pow, ← map_add, P.sq_add_sq, map_zero]

variable (P : Pigments R) (φ : R →ₐ[k] S)

local notation "Q" => P.map φ.toRingHom

private theorem map_invOf_two : φ (⅟(2 : R)) = ⅟(2 : S) := by
  symm
  apply invOf_eq_right_inv
  rw [← map_ofNat φ 2, ← map_mul, mul_invOf_self, map_one]

/-- The specialized dot parameter is the scalar image of the original parameter
(F l.1196–1200). -/
theorem map_teeVal : (Q).teeVal = φ P.teeVal := by
  simp [Pigments.map, teeVal, map_invOf_two φ]

variable {E : Type} [Fintype E]

omit [Invertible (2 : R)] [Invertible (2 : S)] in
/-- The closed cup coefficient specializes by evaluating each pigment unit
(F l.1217–1225, 1341–1345). -/
theorem map_lam (π : Perm E) (σ : E → Bool) : φ (P.lam π σ) = (Q).lam π σ := by
  classical
  by_cases hs : π ∈ colourStabilizer σ
  · rw [P.lam_apply_of_mem hs, (Q).lam_apply_of_mem hs]
    have hu : (Units.map φ.toMonoidHom)
          (∏ C : Quotient (Perm.SameCycle.setoid π), (P.r (σ C.out))⁻¹) =
        ∏ C : Quotient (Perm.SameCycle.setoid π), ((Units.map φ.toMonoidHom) (P.r (σ C.out)))⁻¹ :=
      by simp only [map_prod, map_inv]
    exact congrArg (fun u : Sˣ => (u : S)) hu
  · rw [P.lam_apply_of_not_mem hs, (Q).lam_apply_of_not_mem hs, map_zero]

/-- Evaluation commutes with the chosen dotted generators, including the
inverse-pigment factors at the undotted cups (F l.1217–1225, 1341–1345). -/
theorem map_dotted (π : Perm E) (D : Finset (Quotient (Perm.SameCycle.setoid π)))
    (σ : E → Bool) : φ (P.dotted π D σ) = (Q).dotted π D σ := by
  simp only [dotted, Pi.mul_apply, Finset.prod_apply, map_mul, map_prod, P.map_lam φ]
  simp [Pigments.map, dot, map_invOf_two φ]

end Pigments

namespace Tangle

omit [Invertible (2 : R)] [Invertible (2 : S)] in
private theorem map_chi (φ : R →ₐ[k] S) (p : Prop) :
    φ (Web.chi p) = Web.chi p := by
  by_cases h : p <;> simp [Web.chi, h]

omit [Invertible (2 : R)] [Invertible (2 : S)] in
private theorem map_diagonal (φ : R →ₐ[k] S) {I : Type} [DecidableEq I] (d : I → R) :
    (Matrix.diagonal d).map φ = Matrix.diagonal (fun i => φ (d i)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

omit [Invertible (2 : R)] [Invertible (2 : S)] in
/-- The cylinder on a web specializes to the same state projector
(F l.1196–1200). -/
theorem Web.proj_map (φ : R →ₐ[k] S) {C E : Type} [Fintype E] (W : Web C E) :
    (W.proj : Matrix (E → Bool) (E → Bool) R).map φ = W.proj := by
  classical
  simp only [Web.proj, map_diagonal, map_chi]

variable {P : Pigments R} {C E E' : Type} [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']

/-- Evaluation preserves the generated foam lattice and its degree, including
each gluing operation and the disjoint union of foams (F l.1193–1200, 1272–1275). -/
theorem IsFoam.specialize (φ : R →ₐ[k] S) {W : Web C E} {V : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsFoam P k W V d M) :
    IsFoam (P.map φ.toRingHom) k W V d (M.map φ) := by
  induction h with
  | zero W V d =>
      simpa using (IsFoam.zero (P := P.map φ.toRingHom) (k := k) W V d)
  | add _ _ hf hg =>
      convert hf.add hg using 1
      ext σ τ
      exact map_add φ _ _
  | smul r _ hf =>
      convert hf.smul r using 1
      ext σ τ
      exact φ.toLinearMap.map_smul r _
  | id W =>
      rw [Web.proj_map]
      exact .id W
  | comp _ _ hf hg =>
      rw [Matrix.map_mul]
      exact hf.comp hg
  | dot W p =>
      have he : (W.dotMat P p).map φ = W.dotMat (P.map φ.toRingHom) p := by
        simp [Web.dotMat, map_chi, Pigments.dot, Pigments.map,
          Pigments.map_invOf_two φ]
      rw [he]
      exact .dot W p
  | saddle W a b hab =>
      have he : (W.saddleMat P a b).map φ = W.saddleMat (P.map φ.toRingHom) a b := by
        simp [Web.saddleMat, map_chi, Pigments.map]
      rw [he]
      exact .saddle W a b hab
  | birth W =>
      have he : (W.birthMat P).map φ = W.birthMat (P.map φ.toRingHom) := by
        ext σ τ
        simp [Matrix.map_apply, Web.birthMat, map_chi, Pigments.map]
      rw [he]
      exact .birth W
  | death W =>
      have he : (W.deathMat P).map φ = W.deathMat (P.map φ.toRingHom) := by
        ext σ τ
        simp [Matrix.map_apply, Web.deathMat, map_chi, Pigments.map]
      rw [he]
      exact .death W
  | relabel W e =>
      have he : (W.relabelMat e : Matrix _ _ R).map φ = W.relabelMat e := by
        ext σ τ
        exact map_chi φ _
      rw [he]
      exact .relabel W e
  | reindex f _ hf =>
      rw [Matrix.map_mul, Web.proj_map]
      exact hf.reindex f
  | reglue θ _ hf => exact hf.reglue θ
  | tmul _ _ hf hg =>
      convert hf.tmul hg using 1
      ext σ τ
      exact map_mul φ _ _

namespace FoamCat

variable (P : Pigments R) (φ : R →ₐ[k] S) {B : Type}

/-- Specialize the actual foam category, retaining the degree of every
presented morphism (F l.1196–1200, 1272–1275). -/
def specialize : FoamCat P k B ⥤ FoamCat (P.map φ.toRingHom) k B where
  obj X := ⟨X.E, X.web, X.shift⟩
  map f := ⟨f.val.map φ, f.property.specialize φ⟩
  map_id X := Subtype.ext (Web.proj_map φ X.web)
  map_comp _ _ := Subtype.ext (Matrix.map_mul (f := φ))

instance : (specialize (B := B) P φ).Additive where
  map_add := by
    intro X Y f g
    apply Subtype.ext
    ext σ τ
    exact map_add φ _ _

instance : (specialize (B := B) P φ).Linear k where
  map_smul := by
    intro X Y f r
    apply Subtype.ext
    ext σ τ
    exact φ.toLinearMap.map_smul r _

/-- Evaluate an actual foam matrix and forget quantum degree in the target,
as for the unfiltered Lee marking (F l.1198–1200, 1302–1306). -/
def readSpecialization : FoamCat P k B ⥤ SupportedCat (P.map φ.toRingHom) k B :=
  specialize P φ ⋙ forgetDegree

instance : (readSpecialization (B := B) P φ).Additive :=
  inferInstanceAs ((specialize P φ ⋙ forgetDegree).Additive)

omit [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Entrywise evaluation sends the actual parameter action to multiplication
by its specialized value (F l.1196–1200, 1341–1345). -/
theorem readSpecialization_teeMatrix {I J : Type}
    (M : Matrix (I → Bool) (J → Bool) R) :
    (teeMatrix P k I J M).map φ = φ P.teeVal • M.map φ := by
  ext σ τ
  exact map_mul φ _ _

end FoamCat
end Tangle

namespace Tangle.MatchingModel

variable (P : Pigments R) (φ : R →ₐ[k] S)
variable {E : Type} [Fintype E]
variable (hT : Transcendental k P.teeVal)
variable (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))

include hT hLee hScalar in
/-- A homogeneous matching Hom element is detected by entrywise evaluation at
the Lee parameter. Each dotted subset has at most one allowed T exponent in
the given quantum degree (F l.1341–1354). -/
theorem arcHomDegree_eq_zero_of_lee (a b : Arc P k E) (q : ℤ) (x : a ⟶ b)
    (hx : x ∈ arcHomDegree P a b q) (he : ∀ σ, φ (x.val σ) = 0) : x = 0 := by
  classical
  let π := b.perm⁻¹ * a.perm
  let Q := P.map φ.toRingHom
  let B := Arc₀.homBasis hT a b
  let c := B.repr x
  let d : Finset (Quotient (Perm.SameCycle.setoid π)) → S := fun D =>
    ∑ y ∈ c.support with y.2 = D, algebraMap k S (c y)
  have hg : ∀ y ∈ c.support, monomialDegree P a b y = q :=
    ((B.mem_span_image).1 ((arcHomDegree_eq_basisSpan P hT a b q).le hx))
  have hsum : ∑ D, d D • (Q).dotted π D = 0 := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, d, Finset.sum_smul]
    have hread : ∑ y ∈ c.support, algebraMap k S (c y) • Q.dotted π y.2 σ = 0 := by
      let read : (a ⟶ b) →ₗ[k] S :=
        φ.toLinearMap.comp ((LinearMap.proj σ).comp (P.homSub k π).subtype)
      have hB (y : ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) :
          read (B y) = Q.dotted π y.2 σ := by
        change φ ((P.homBasis hT π y).val σ) = _
        rw [P.homBasis_apply, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow,
          show P.tee σ = P.teeVal from rfl, hLee, one_pow, one_mul, P.map_dotted φ]
      have hf := congrArg read (B.linearCombination_repr x)
      rw [Finsupp.linearCombination_apply, map_finsuppSum] at hf
      have he' : read x = 0 := he σ
      rw [he'] at hf
      simpa only [c, Finsupp.sum, map_smul, hB, Algebra.smul_def, Algebra.algebraMap_self,
        RingHom.id_apply] using hf
    rw [← Finset.sum_fiberwise c.support Prod.snd] at hread
    refine (Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun y hy => ?_).trans hread
    rw [(Finset.mem_filter.mp hy).2]
  have hd := (Q).dotted_injective π d hsum
  apply B.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro y
  by_contra hy
  have hy' : y ∈ c.support :=
    Finsupp.mem_support_iff.2 (by simpa only [c, Finsupp.zero_apply] using hy)
  have hd' : d y.2 = 0 := congrFun hd y.2
  rw [show d y.2 = algebraMap k S (c y) by
    unfold d
    apply Finset.sum_eq_single_of_mem y
      (show y ∈ c.support.filter (fun z => z.2 = y.2) from Finset.mem_filter.2 ⟨hy', rfl⟩)
    intro z hz hzy
    have hz' := Finset.mem_filter.1 hz
    have hj : z.1 = y.1 := by
      have hgy := hg y hy'
      have hgz := hg z hz'.1
      simp only [monomialDegree, hz'.2] at hgz
      unfold monomialDegree at hgy
      omega
    exact (hzy (Prod.ext hj hz'.2)).elim] at hd'
  exact hy (hScalar (hd'.trans (map_zero _).symm))

variable [DecidableEq E]

include hT hLee hScalar in
/-- Evaluation after forgetting quantum grading is injective on each actual
homogeneous matching foam Hom (F l.1341–1354). -/
theorem readSpecialization_matching_injective (a b : Arc P k E) (n m : ℤ) :
    Function.Injective ((FoamCat.readSpecialization P φ).map :
      (obj P a n ⟶ obj P b m) → _) := by
  intro f g hfg
  let x := decodeHom P a b n m (f - g)
  have hx : x ∈ arcHomDegree P a b (m - n) := by
    rw [← arcInclusion_range P a b (m - n)]
    exact ⟨(arcFoamEquiv P a b (m - n)).symm (f - g), rfl⟩
  let M : Matrix (E → Bool) (E → Bool) R := (f - g).val
  have hxval : x.val = decode (k := k) P M := decodeHom_val P a b n m (f - g)
  have hval : ∀ σ τ : E → Bool, φ (f.val σ τ) = φ (g.val σ τ) :=
    fun σ τ => congrArg (fun v => v.val σ τ) hfg
  have hM (σ τ : E → Bool) : φ (M σ τ) = 0 := by
    change φ (f.val σ τ - g.val σ τ) = 0
    rw [map_sub, hval, sub_self]
  have hx0 : x = 0 := arcHomDegree_eq_zero_of_lee P φ hT hLee hScalar a b (m - n) x hx (by
    intro σ
    rw [hxval, decode_apply, Pi.mul_apply, Matrix.diag_apply, map_mul, hM, mul_zero])
  have hdecode : decode (k := k) P M = 0 :=
    hxval.symm.trans (congrArg (fun z : a ⟶ b => (z.val : ColFun E R)) hx0)
  have henc : encode (k := k) P (decode (k := k) P M) = M :=
    encode_decode P (f - g).property.supported
  apply sub_eq_zero.mp
  apply Subtype.ext
  change M = 0
  simpa only [hdecode, map_zero] using henc.symm

include hT hLee hScalar in
/-- After compressing to matching generators, two slide-square readings equal
in the unfiltered Lee matrix homotopy category have the same projected map
over the polynomial parameter. The stored shifts allow every fixed quantum
degree (F l.1341–1354). -/
theorem compressed_eq_of_lee {K L : Cx (FoamCat P k E)}
    (a b : Arc P k E) (n m : ℤ)
    (e : Cx.HEquiv K (Cx.single (obj P a n) 0))
    (e' : Cx.HEquiv L (Cx.single (obj P b m) 0))
    (f g : K ⟶ L)
    (h : Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
      ((Cx.map (FoamCat.readSpecialization P φ)).map g)) :
    e.inv ≫ f ≫ e'.hom = e.inv ≫ g ≫ e'.hom := by
  let F := FoamCat.readSpecialization (B := E) P φ
  let u := e.inv ≫ f ≫ e'.hom
  let v := e.inv ≫ g ≫ e'.hom
  have hc : Cx.Homotopic ((Cx.map F).map u) ((Cx.map F).map v) := by
    simpa only [u, v, Functor.map_comp, Category.assoc] using
      (h.comp_left ((Cx.map F).map e'.hom)).comp_right ((Cx.map F).map e.inv)
  obtain ⟨H⟩ := hc
  have hleft : ((Cx.map F).obj (Cx.single (obj P a n) 0)).d = 0 :=
    Cx.mapMat_map_zero F _ _
  have hright : ((Cx.map F).obj (Cx.single (obj P b m) 0)).d = 0 :=
    Cx.mapMat_map_zero F _ _
  have hmatrix := H.eq
  rw [hleft, hright, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] at hmatrix
  have heval : F.map (u.f () ()) = F.map (v.f () ()) :=
    congrFun (congrFun hmatrix ()) ()
  have hentry := readSpecialization_matching_injective P φ hT hLee hScalar a b n m heval
  apply Cx.hom_ext
  funext i j
  cases i
  cases j
  exact hentry

include hT hLee hScalar in
/-- A Lee homotopy of the slide-square readings lifts to an equivariant
homotopy when the actual coefficient endpoints reduce to shifted matching
generators (F l.1346–1354). Mapping this homotopy by the reduced foam functor
gives the same comparison at T = 0 (F l.1383). -/
theorem homotopic_of_lee {K L : Cx (FoamCat P k E)}
    (a b : Arc P k E) (n m : ℤ)
    (e : Cx.HEquiv K (Cx.single (obj P a n) 0))
    (e' : Cx.HEquiv L (Cx.single (obj P b m) 0))
    (f g : K ⟶ L)
    (h : Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
      ((Cx.map (FoamCat.readSpecialization P φ)).map g)) :
    Cx.Homotopic f g := by
  have hcomp := compressed_eq_of_lee P φ hT hLee hScalar a b n m e e' f g h
  have hu (u : K ⟶ L) :
      Cx.Homotopic (e.hom ≫ (e.inv ≫ u ≫ e'.hom) ≫ e'.inv) u := by
    have hl : Cx.Homotopic (e.hom ≫ (e.inv ≫ u ≫ e'.hom) ≫ e'.inv)
        (u ≫ e'.hom ≫ e'.inv) := by
      simpa only [Category.assoc, Category.id_comp] using
        e.hom_inv.comp_left (u ≫ e'.hom ≫ e'.inv)
    have hr : Cx.Homotopic (u ≫ e'.hom ≫ e'.inv) u := by
      simpa only [Category.assoc, Category.comp_id] using e'.hom_inv.comp_right u
    exact hl.trans hr
  exact (hu f).symm.trans
    ((Cx.Homotopic.of_eq (congrArg (fun u => e.hom ≫ u ≫ e'.inv) hcomp)).trans (hu g))

end Tangle.MatchingModel
end ExoticS4.Gl2

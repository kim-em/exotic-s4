/- Closed undotted R1 placements in MM12 (F l.1272–1283; Bar-Natan §8.3, Figure 13). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# MM12: closed undotted cup and cap comparisons

In the upward negative variant, the two R1 removals cap the different circles in the
degree-zero resolution; the final Morse death caps the survivor. In the downward
positive variant, a birth is followed by a cup into either component of that resolution.
Every matrix is an actual undotted cup, cap or relabelling cylinder. Both terms of each
crossing complex are retained. The empty source/target shifts are respectively +2 and -2.

These are the bare-circle undotted formulas of `Reidemeister/One.lean`.
`MM12Transport` proves the closed-core dictionary for both decorated components;
`MM12Decorated` constructs the negative decorated birth clips and their exact raw
opposite-sign comparison. Identifying all bare-coordinate events with the transported
standard maps, the positive decorated reverse clips, blue-oriented geometric templates,
ETW normalization comparison, and local rank-one Hom reduction/certificate remain open.
This file does not infer the decorated MM12 comparison from Bar-Natan's up-to-sign
argument (text l.1897–1908 in `mmC-bn.txt`). No missing input is assumed by the proofs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.MM12

open CategoryTheory Equiv Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The empty target, with the two cap degree shifts already recorded. -/
abbrev empty : FoamCat P k Empty :=
  ⟨Empty, ⟨1, Function.Embedding.refl Empty⟩, -2⟩

/-- The surviving circle, ready for the final Morse death. -/
abbrev circle : FoamCat P k Empty := (empty (P := P) (k := k)).withCircle 1

/-- The two-circle oriented smoothing, at quantum shift zero. -/
abbrev pair : FoamCat P k Empty := (circle (P := P) (k := k)).withCircle 1

/-- The first component of the oriented smoothing; `none` is the other component. -/
abbrev oldArc : (pair (P := P) (k := k)).E := some none

/-- The actual closed negative crossing, before either R1 removal. -/
abbrev negativeCurl : Diagram P k Empty :=
  .negative pair oldArc none (Option.some_ne_none none)

/-- Exchange the two circles in the oriented smoothing. -/
abbrev exchange : (pair (P := P) (k := k)).E ≃ (pair (P := P) (k := k)).E :=
  Equiv.swap oldArc none

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem pair_next : (pair (P := P) (k := k)).web.next = 1 :=
  Equiv.ext fun a => match a with
    | none => rfl
    | some none => rfl
    | some (some e) => nomatch e

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem pair_relabel :
    (pair (P := P) (k := k)).web.relabel exchange = pair.web := by
  exact Web.ext (Equiv.ext fun a => by
    simpa only [Web.relabel, pair_next, Equiv.permCongr_apply, Equiv.Perm.one_apply] using
      Equiv.apply_symm_apply exchange a)
    (Function.Embedding.ext fun e => nomatch e)

/-- The degree-zero cylinder exchanging the two closed smoothing components. -/
def exchangeFoam : pair (P := P) (k := k) ⟶ pair :=
  FoamCat.homMk (pair.web.relabelMat exchange) (by
    simpa only [pair_relabel, sub_self] using
      (IsFoam.relabel (P := P) (k := k) (pair (P := P) (k := k)).web exchange))

/-- The raw negative R1 cap at the second placement, in the same exact presentation. -/
def oppositeCap : pair (P := P) (k := k) ⟶ circle := exchangeFoam ≫ circle.death

/-- A map out of the first term of a complex in degrees zero and one. -/
def firstProjection {A : Type*} [Category A] [Preadditive A] {X Y Z : A}
    (d : X ⟶ Y) (f : X ⟶ Z) : Cx.twoTerm d 0 ⟶ Cx.single Z 0 where
  f := fun b _ => match b with | false => f | true => 0
  deg := by rintro (_ | _) _ h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single Z 0).d = 0 from rfl, Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    change (∑ j : Bool, Cx.twoTermD d b j ≫
      (show (Cx.twoTermX X Y).X j ⟶ Z from match j with | false => f | true => 0)) = 0
    rw [Fintype.sum_bool]
    cases b <;> exact (congrArg₂ (· + ·) Limits.comp_zero Limits.zero_comp).trans
      (zero_add 0)

/-- The reflected empty source has the opposite total quantum shift. -/
abbrev birthSource : FoamCat P k Empty :=
  ⟨Empty, ⟨1, Function.Embedding.refl Empty⟩, 2⟩

/-- The newborn circle before a positive curl insertion. -/
abbrev newborn : FoamCat P k Empty := (birthSource (P := P) (k := k)).withCircle (-1)

/-- The nonoriented smoothing of the closed positive crossing. -/
abbrev positiveOther : FoamCat P k Empty :=
  ⟨(pair (P := P) (k := k)).E, pair.web.surgery oldArc none, 0⟩

/-- The actual positive curl, retaining both resolutions. -/
abbrev positiveCurl : Diagram P k Empty :=
  .positive positiveOther oldArc none (Option.some_ne_none none)

/-- The degree-zero positive resolution is the same two-circle presentation as above. -/
theorem positive_last : (positiveCurl (P := P) (k := k)).complex.X.X true = pair :=
  congrArg (fun W => (⟨(pair (P := P) (k := k)).E, W, 0⟩ : FoamCat P k Empty))
    (Web.surgery_surgery pair.web oldArc none)

/-- The undotted positive R1 cup in the exact last resolution. -/
def positiveCup : newborn (P := P) (k := k) ⟶ positiveCurl.complex.X.X true :=
  newborn.birth ≫ eqToHom positive_last.symm

/-- The positive cup at the other placement. -/
def oppositeCup : newborn (P := P) (k := k) ⟶ positiveCurl.complex.X.X true :=
  newborn.birth ≫ exchangeFoam ≫ eqToHom positive_last.symm

/-- A chain map into the final term of a complex in degrees minus one and zero. -/
def lastInclusion {A : Type*} [Category A] [Preadditive A] {X Y Z : A}
    (d : X ⟶ Y) (f : Z ⟶ Y) : Cx.single Z 0 ⟶ Cx.twoTerm d (-1) where
  f := fun _ b => match b with | false => 0 | true => f
  deg := by rintro _ (_ | _) h <;> first | exact (h rfl).elim | rfl
  comm := by
    rw [show (Cx.single Z 0).d = 0 from rfl, Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    change (0 : Z ⟶ (Cx.twoTermX X Y).X b) =
      ∑ j : Bool, (show Z ⟶ (Cx.twoTermX X Y).X j from
        match j with | false => 0 | true => f) ≫ Cx.twoTermD d j b
    rw [Fintype.sum_bool]
    cases b <;> exact ((congrArg₂ (· + ·) Limits.comp_zero Limits.zero_comp).trans
      (zero_add 0)).symm

/-- The undotted cup/cap placements in the two displayed shaded variants. -/
inductive Event : {C : Type} → Diagram P k C → Diagram P k C → Type
  | removeLeft : Event negativeCurl (.flat circle)
  | removeRight : Event negativeCurl (.flat circle)
  | insertLeft : Event (.flat newborn) positiveCurl
  | insertRight : Event (.flat newborn) positiveCurl

namespace Event

/-- The undotted R1 cup/cap formulas in bare-circle coordinates. -/
def map {C : Type} {D E : Diagram P k C} : Event D E → (D.complex ⟶ E.complex)
  | .removeLeft => firstProjection _ circle.death
  | .removeRight => firstProjection _ oppositeCap
  | .insertLeft => lastInclusion _ positiveCup
  | .insertRight => lastInclusion _ oppositeCup

end Event

/-- Upward MM12 at the first placement: remove the negative curl, then kill the circle. -/
def reverseLeft : Movie (Event (P := P) (k := k)) negativeCurl (.flat empty) :=
  .then (.event .removeLeft) (.morse (.death empty))

/-- Upward MM12 at the other placement, with exactly the same source and target. -/
def reverseRight : Movie (Event (P := P) (k := k)) negativeCurl (.flat empty) :=
  .then (.event .removeRight) (.morse (.death empty))

/-- Downward positive MM12: birth followed by the undotted positive R1 insertion. -/
def left : Movie (Event (P := P) (k := k)) (.flat birthSource) positiveCurl :=
  .then (.morse (.birth birthSource)) (.event .insertLeft)

/-- The second insertion uses the other component of the same oriented smoothing. -/
def right : Movie (Event (P := P) (k := k)) (.flat birthSource) positiveCurl :=
  .then (.morse (.birth birthSource)) (.event .insertRight)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem circle_adm (σ : (circle (P := P) (k := k)).E → Bool) : circle.web.Adm σ :=
  fun p _ => match p with | none => rfl | some e => nomatch e

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem pair_adm (σ : (pair (P := P) (k := k)).E → Bool) : pair.web.Adm σ :=
  fun p _ => congrArg σ (Equiv.congr_fun pair_next p)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem empty_adm (σ : Empty → Bool) :
    (empty (P := P) (k := k)).web.Adm σ := fun p => nomatch p

/-- The composite of the two actual deaths has the product of the two cap coefficients. -/
theorem doubleCap_entry (σ : (pair (P := P) (k := k)).E → Bool) (τ : Empty → Bool) :
    ((circle.death ≫ (empty (P := P) (k := k)).death).val σ τ) =
      (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (σ oldArc))⁻¹ : Rˣ) : R) := by
  change (circle.web.deathMat P ⬝ empty.web.deathMat P) σ τ = _
  have ht : (σ ∘ some) ∘ some = τ := Subsingleton.elim _ _
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ some)]
  · simp only [Web.deathMat, circle_adm (P := P) (k := k) (σ ∘ some),
      empty_adm (P := P) (k := k) τ, ht, and_self, chi_pos trivial,
      one_mul, Function.comp_apply]
  · intro b _ hb
    rw [Web.deathMat, chi_neg (fun h => hb h.2.symm), zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Left multiplication by the actual exchange cylinder permutes the input state. -/
theorem exchangeFoam_mul_apply {J : Type*}
    (M : Matrix ((pair (P := P) (k := k)).E → Bool) J R)
    (σ : pair.E → Bool) (τ : J) :
    ((exchangeFoam (P := P) (k := k)).val ⬝ M) σ τ = M (σ ∘ exchange.symm) τ := by
  change (pair.web.relabelMat exchange ⬝ M) σ τ = _
  have ht : (σ ∘ exchange.symm) ∘ exchange = σ :=
    funext fun a => congrArg σ (Equiv.symm_apply_apply exchange a)
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ exchange.symm)]
  · simp only [Web.relabelMat, pair_adm (P := P) (k := k) σ, ht, and_self,
      chi_pos trivial, one_mul]
  · intro b _ hb
    rw [Web.relabelMat, chi_neg (fun h => hb ((exchange.eq_comp_symm b σ).2 h.2)),
      zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Capping the two components in either order is exactly the same foam map. -/
theorem oppositeCap_death : oppositeCap (P := P) (k := k) ≫ empty.death =
    circle.death ≫ empty.death :=
  (Category.assoc exchangeFoam circle.death empty.death).trans
    (FoamCat.hom_ext (Matrix.ext fun σ τ => by
      change ((exchangeFoam (P := P) (k := k)).val ⬝ (circle.death ≫ empty.death).val) σ τ = _
      rw [exchangeFoam_mul_apply, doubleCap_entry, doubleCap_entry]
      simpa only [exchange, Equiv.symm_swap, Function.comp_apply,
        Equiv.swap_apply_right, Equiv.swap_apply_left] using
          mul_comm (((P.r (σ oldArc))⁻¹ : Rˣ) : R) (((P.r (σ none))⁻¹ : Rˣ) : R)))

/-- The two actual upward clips agree as chain maps, including the degree-one term. -/
theorem map_reverseLeft_eq_reverseRight :
    (reverseLeft (P := P) (k := k)).map Event.map = reverseRight.map Event.map :=
  Cx.hom_ext (funext fun b => funext fun (_ : Unit) => match b with
    | true => rfl
    | false => by
        change (∑ _ : Unit, circle.death ≫ (empty (P := P) (k := k)).death) =
          ∑ _ : Unit, oppositeCap ≫ empty.death
        simpa only [Fintype.sum_unique] using (oppositeCap_death (P := P) (k := k)).symm)

/-- The degree-zero component is precisely the pair of undotted deaths. -/
theorem reverseLeft_component :
    (((reverseLeft (P := P) (k := k)).map Event.map).f false ()) =
      circle.death ≫ empty.death := by
  change (∑ _ : Unit, circle.death ≫ (empty (P := P) (k := k)).death) = _
  exact Fintype.sum_unique _

/-- Normalize the two cap units, without introducing a choice of sign. This is an
R-valued test on actual matrices, not an asserted local Hom spanning theorem. -/
def reverseCoefficient (φ : (negativeCurl (P := P) (k := k)).complex ⟶
    (Diagram.flat (empty (P := P) (k := k))).complex)
    (σ : (pair (P := P) (k := k)).E → Bool) : R :=
  (P.r (σ none) : R) * ((φ.f false ()).val σ (fun e => nomatch e) *
    (P.r (σ oldArc) : R))

/-- Every pigment assignment gives normalized coefficient +1 on the upward left clip. -/
theorem reverseCoefficient_left (σ : (pair (P := P) (k := k)).E → Bool) :
    reverseCoefficient ((reverseLeft (P := P) (k := k)).map Event.map) σ = 1 := by
  simp only [reverseCoefficient, reverseLeft_component, doubleCap_entry,
    mul_assoc, Units.inv_mul, mul_one, Units.mul_inv]

/-- The second placement has the same normalized coefficient +1. -/
theorem reverseCoefficient_right (σ : (pair (P := P) (k := k)).E → Bool) :
    reverseCoefficient ((reverseRight (P := P) (k := k)).map Event.map) σ = 1 :=
  (congrArg (fun φ => reverseCoefficient φ σ)
    (map_reverseLeft_eq_reverseRight (P := P) (k := k)).symm).trans
      (reverseCoefficient_left σ)

/-- The tested raw entry is nonzero, before multiplying by its normalizing units. -/
theorem reverseLeft_entry_ne_zero [Nontrivial R]
    (σ : (pair (P := P) (k := k)).E → Bool) :
    ((((reverseLeft (P := P) (k := k)).map Event.map).f false ()).val σ
      (fun e => nomatch e)) ≠ 0 :=
  fun h => one_ne_zero ((reverseCoefficient_left σ).symm.trans
    (show reverseCoefficient ((reverseLeft (P := P) (k := k)).map Event.map) σ = 0 from by
      simp only [reverseCoefficient, h, zero_mul, mul_zero]))

/-- The displayed upward variant has honest homotopy with scalar +1. -/
theorem reverseHomotopic :
    Cx.Homotopic ((reverseLeft (P := P) (k := k)).map Event.map)
      (reverseRight.map Event.map) := .of_eq map_reverseLeft_eq_reverseRight

/-- The proved closed comparison extends through every presented exterior. -/
theorem reverseInContext {C : Type} (H : DiagramContext P k Empty C) :
    Cx.Homotopic ((Movie.inContext H (reverseLeft (P := P) (k := k))).map Event.map)
      ((Movie.inContext H reverseRight).map Event.map) :=
  H.map_homotopic reverseHomotopic

/-- A mixed-pigment state kills the only possible outgoing differential. -/
theorem saddle_row_zero (σ : (pair (P := P) (k := k)).E → Bool)
    (hne : σ oldArc ≠ σ none) (τ : pair.E → Bool) :
    (((pair (P := P) (k := k)).saddle (Option.some_ne_none none)).val σ τ) = 0 := by
  change pair.web.saddleMat P oldArc none σ τ = 0
  simp [Web.saddleMat, Matrix.diagonal_apply, chi, hne]

/-- The mixed-pigment test descends through homotopy: the saddle has a zero row there.
Equal-pigment tests are not asserted to be homotopy invariant. -/
theorem reverseCoefficient_homotopic
    {φ ψ : (negativeCurl (P := P) (k := k)).complex ⟶ (Diagram.flat empty).complex}
    (h : Cx.Homotopic φ ψ) (σ : pair.E → Bool) (hne : σ oldArc ≠ σ none) :
    reverseCoefficient φ σ = reverseCoefficient ψ σ := by
  have he := congrFun (congrFun h.some.eq false) ()
  let h₁ : (pair (P := P) (k := k)).surgery oldArc none ⟶ empty := h.some.h true ()
  let h₀ : pair (P := P) (k := k) ⟶ empty := h.some.h false ()
  let φ₀ : pair (P := P) (k := k) ⟶ empty := φ.f false ()
  let ψ₀ : pair (P := P) (k := k) ⟶ empty := ψ.f false ()
  simp only [Mat_.add_apply, Mat_.comp_apply] at he
  change φ₀ =
    ((∑ j : Bool,
      (show pair (P := P) (k := k) ⟶ (negativeCurl (P := P) (k := k)).complex.X.X j from
        (negativeCurl (P := P) (k := k)).complex.d false j) ≫
      (show (negativeCurl (P := P) (k := k)).complex.X.X j ⟶ empty from h.some.h j ())) +
      (∑ _ : Unit, h₀ ≫ (0 : empty ⟶ empty))) + ψ₀ at he
  rw [Fintype.sum_bool, Fintype.sum_unique] at he
  change φ₀ =
    (((pair (P := P) (k := k)).saddle (Option.some_ne_none none) ≫ h₁ +
      (0 : pair ⟶ pair) ≫ h₀) +
      h₀ ≫ (0 : empty ⟶ empty)) + ψ₀ at he
  simp only [Limits.zero_comp, Limits.comp_zero, add_zero] at he
  have hc := congrArg (fun f : pair (P := P) (k := k) ⟶ empty =>
    f.val σ (fun e => nomatch e)) he
  simp only [FoamCat.add_val, Matrix.add_apply, FoamCat.comp_val, Matrix.mul_apply,
    saddle_row_zero σ hne, zero_mul, Finset.sum_const_zero, zero_add] at hc
  unfold reverseCoefficient
  congr 2
  convert hc using 2
  all_goals exact funext fun e => Empty.elim e

/-- The mixed-pigment test sees scalar multiplication through the actual coefficient map. -/
theorem reverseCoefficient_smul
    (φ : (negativeCurl (P := P) (k := k)).complex ⟶ (Diagram.flat empty).complex)
    (c : k) (σ : pair.E → Bool) :
    reverseCoefficient (Cx.smulMap c φ) σ =
      algebraMap k R c * reverseCoefficient φ σ := by
  simp only [reverseCoefficient, Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def, mul_left_comm, mul_assoc]

/-- A homotopy-class scalar is forced to be +1 by the actual mixed-pigment entry.
The local Hom spanning statement remains a separate obligation. -/
theorem reverse_scalar_one [FaithfulSMul k R]
    {φ : (negativeCurl (P := P) (k := k)).complex ⟶ (Diagram.flat empty).complex}
    {c : k} (h : Cx.Homotopic φ (Cx.smulMap c (reverseLeft.map Event.map)))
    (σ : pair.E → Bool) (hne : σ oldArc ≠ σ none)
    (hφ : reverseCoefficient φ σ = 1) : c = 1 :=
  FaithfulSMul.algebraMap_injective k R (by
    simpa only [reverseCoefficient_smul, reverseCoefficient_left, mul_one, hφ, map_one]
      using (reverseCoefficient_homotopic h σ hne).symm)

/-- The mixed-pigment coefficient proves that the actual clip is not nullhomotopic.
Scalar multiplication by zero supplies the zero chain map explicitly. -/
theorem reverseLeft_not_nullhomotopic [Nontrivial R] :
    ¬ Cx.Homotopic ((reverseLeft (P := P) (k := k)).map Event.map)
      (Cx.smulMap (0 : k) (reverseLeft.map Event.map)) :=
  fun h => one_ne_zero ((reverseCoefficient_left (fun a => a.isNone)).symm.trans
    ((reverseCoefficient_homotopic h (fun a => a.isNone) Bool.false_ne_true).trans (by
      simp only [reverseCoefficient_smul, map_zero, zero_mul])))

/-- The exchange of the two circles is its own reflected cylinder. -/
theorem exchangeFoam_transpose :
    (exchangeFoam (P := P) (k := k)).val.transpose = exchangeFoam.val := by
  simp only [exchangeFoam, FoamCat.homMk_val, Web.transpose_relabelMat, pair_relabel,
    exchange, Equiv.symm_swap]

/-- Birth and death have transposed matrices, with the opposite stored shifts. -/
theorem reflected_empty_death :
    ((empty (P := P) (k := k)).death).val.transpose =
      (birthSource (P := P) (k := k)).birth.val := rfl

/-- The second cap reflects to the second cup. -/
theorem reflected_circle_death :
    ((circle (P := P) (k := k)).death).val.transpose =
      (newborn (P := P) (k := k)).birth.val := rfl

/-- Two births are invariant under exchanging the two newborn components. This is
the reflection of the proved two-cap equality, with the opposite quantum shifts. -/
theorem doubleCup_exchange :
    (birthSource (P := P) (k := k)).birth ≫ newborn.birth ≫ exchangeFoam =
      birthSource.birth ≫ newborn.birth := by
  apply FoamCat.hom_ext
  have h := congrArg (fun f : pair (P := P) (k := k) ⟶ empty => f.val.transpose)
    (oppositeCap_death (P := P) (k := k))
  simpa only [oppositeCap, FoamCat.comp_val, Matrix.transpose_mul,
    exchangeFoam_transpose, reflected_empty_death (P := P) (k := k),
    reflected_circle_death (P := P) (k := k),
    Matrix.mul_assoc] using h

/-- The two actual downward positive clips agree as chain maps. -/
theorem map_left_eq_right :
    (left (P := P) (k := k)).map Event.map = right.map Event.map := by
  apply Cx.hom_ext
  refine funext fun (_ : Unit) => funext fun b => match b with
    | false => rfl
    | true => ?_
  change (∑ _ : Unit, (birthSource (P := P) (k := k)).birth ≫
    positiveCup (P := P) (k := k)) =
      ∑ _ : Unit, birthSource.birth ≫ oppositeCup (P := P) (k := k)
  simpa only [Fintype.sum_unique, positiveCup, oppositeCup, Category.assoc] using
    congrArg (fun f : birthSource (P := P) (k := k) ⟶ pair =>
      f ≫ eqToHom positive_last.symm) (doubleCup_exchange (P := P) (k := k)).symm

/-- After the explicit resolution identification, the downward component is two births. -/
theorem left_component :
    (((left (P := P) (k := k)).map Event.map).f () true) ≫ eqToHom positive_last =
      birthSource.birth ≫ newborn.birth := by
  change (∑ _ : Unit, (birthSource (P := P) (k := k)).birth ≫
    positiveCup (P := P) (k := k)) ≫ eqToHom positive_last = _
  simp only [Fintype.sum_unique, positiveCup, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The actual downward component is the transposed two-cap matrix. -/
theorem doubleCup_val :
    ((birthSource (P := P) (k := k)).birth ≫ newborn.birth).val =
      (circle.death ≫ empty.death).val.transpose :=
  (congrArg₂ (· ⬝ ·) (reflected_empty_death (P := P) (k := k))
    (reflected_circle_death (P := P) (k := k))).symm.trans (Matrix.transpose_mul _ _).symm

/-- Read the downward component in the displayed two-circle coordinates and normalize
its two cup units. The endpoint transport is the proved resolution identification. -/
def coefficient (φ : (Diagram.flat (birthSource (P := P) (k := k))).complex ⟶
    positiveCurl.complex) (σ : (pair (P := P) (k := k)).E → Bool) : R :=
  (P.r (σ none) : R) * (((φ.f () true ≫ eqToHom positive_last).val
    (fun e => nomatch e) σ) * (P.r (σ oldArc) : R))

/-- Every state gives coefficient +1 on the downward left clip. -/
theorem coefficient_left (σ : (pair (P := P) (k := k)).E → Bool) :
    coefficient ((left (P := P) (k := k)).map Event.map) σ = 1 := by
  simp only [coefficient, left_component, doubleCup_val (P := P) (k := k),
    Matrix.transpose_apply, doubleCap_entry, mul_assoc, Units.inv_mul, mul_one, Units.mul_inv]

/-- The downward right clip has the same normalized coefficient +1. -/
theorem coefficient_right (σ : (pair (P := P) (k := k)).E → Bool) :
    coefficient ((right (P := P) (k := k)).map Event.map) σ = 1 :=
  (congrArg (fun φ => coefficient φ σ) (map_left_eq_right (P := P) (k := k)).symm).trans
    (coefficient_left σ)

/-- The tested actual downward entry is nonzero before multiplying by its units. -/
theorem left_entry_ne_zero [Nontrivial R]
    (σ : (pair (P := P) (k := k)).E → Bool) :
    ((((left (P := P) (k := k)).map Event.map).f () true ≫ eqToHom positive_last).val
      (fun e => nomatch e) σ) ≠ 0 :=
  fun h => one_ne_zero ((coefficient_left σ).symm.trans
    (show coefficient ((left (P := P) (k := k)).map Event.map) σ = 0 from by
      simp only [coefficient, h, zero_mul, mul_zero]))

/-- The downward positive comparison is an honest homotopy, with scalar +1. -/
theorem homotopic :
    Cx.Homotopic ((left (P := P) (k := k)).map Event.map) (right.map Event.map) :=
  .of_eq map_left_eq_right

/-- The downward comparison extends through every presented exterior. -/
theorem inContext {C : Type} (H : DiagramContext P k Empty C) :
    Cx.Homotopic ((Movie.inContext H (left (P := P) (k := k))).map Event.map)
      ((Movie.inContext H right).map Event.map) := H.map_homotopic homotopic

end ExoticS4.Gl2.Tangle.MovieMove.MM12

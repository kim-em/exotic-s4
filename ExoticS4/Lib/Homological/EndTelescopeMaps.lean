module

public import ExoticS4.Lib.Homological.EndTelescopeFractions
import all ExoticS4.Lib.Homological.DirectedComplex

/-!
# Maps of endomorphism telescopes and local quasi-isomorphisms

Section F:5.3 (F l.3155–3179) inverts an end action by the telescope
`A → A → ⋯` along it. To compare telescopes of different Hom complexes, for
instance a geometric Hom complex with a model of it, one needs the telescope
to be functorial in chain maps that intertwine the end actions, and one needs
to know which such maps become quasi-isomorphisms after inverting the action.

Let `φ : A → B` be a chain map with `φ ∘ f = g ∘ φ` for bidegree-zero chain
endomorphisms `f` of `A` and `g` of `B`.

* **Functoriality.** `φ` induces a chain map `telescopeMap φ` of telescopes,
  applying `φ` at every stage. It commutes with the stage insertions and with
  the inverted end actions, and is compatible with identities and composition
  (`telescopeMap_incl`, `telescopeMap_telescopeEnd`, `telescopeMap_id`,
  `telescopeMap_comp`). The inverted end action itself is the telescope map of
  `f` (`telescopeEnd_eq_telescopeMap`).
* **Local quasi-isomorphisms.** `telescopeMap φ` is injective on cohomology
  exactly when every class killed by `φ` is killed by a power of `f`, and
  surjective exactly when every class of `B` becomes a `φ`-image after a power
  of `g` (`telescopeMap_mapH_injective_iff`,
  `telescopeMap_mapH_surjective_iff`). So `telescopeMap φ` is a
  quasi-isomorphism exactly when the kernel and cokernel of `φ` on cohomology
  are torsion for the end actions (`telescopeMap_quasiIso_iff`); in particular
  quasi-isomorphisms induce quasi-isomorphisms of telescopes
  (`telescopeMap_quasiIso_of_quasiIso`).
* **Already invertible actions.** The insertion of `A` at stage zero is a
  quasi-isomorphism exactly when `f` is already invertible on cohomology
  (`telescopeIncl_zero_quasiIso_iff`).

The geometric Hom telescopes of F.24 and the cap Kan comparison remain inputs.
-/

public section

namespace ExoticS4.GComplex

open Module Module.DirectLimit

variable {k : Type} [CommRing k]

/-! ### Telescope maps -/

section Map

variable {A B : GComplex k} {f : Hom A A} {g : Hom B B}

private theorem exists_incl_f' (f : Hom A A) (z : (endTelescope f).colimit.V) :
    ∃ (i : ℕ) (x : A.V), (telescopeIncl f i).f x = z := by
  obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of
    (show Module.DirectLimit (fun i => ((endTelescope f).stage i).V)
      (fun i j h => ((endTelescope f).transition i j h).f) from z)
  exact ⟨i, x, rfl⟩

private theorem iter_intertwine (φ : Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (n : ℕ) (x : A.V) : φ.f ((f.iter n).f x) = (g.iter n).f (φ.f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change φ.f (f.f ((f.iter n).f x)) = g.f ((g.iter n).f (φ.f x))
    rw [h, ih]

/-- The linear map of telescopes applying `φ` at every stage. -/
private noncomputable def telescopeMapLin (φ : Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x)) :
    (endTelescope f).colimit.V →ₗ[k] (endTelescope g).colimit.V :=
  lift k ℕ (fun i => ((endTelescope f).stage i).V)
    (fun i j h => ((endTelescope f).transition i j h).f)
    (fun i => (telescopeIncl g i).f ∘ₗ φ.f) fun i j hij (x : A.V) => by
      change (telescopeIncl g j).f (φ.f ((f.iter (j - i)).f x)) = (telescopeIncl g i).f (φ.f x)
      rw [iter_intertwine φ h]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Nat.add_sub_cancel_left]
      exact telescopeIncl_iter g i n (φ.f x)

private theorem telescopeMapLin_incl (φ : Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (i : ℕ) (x : A.V) :
    telescopeMapLin φ h ((telescopeIncl f i).f x) = (telescopeIncl g i).f (φ.f x) :=
  lift_of (G := fun i => ((endTelescope f).stage i).V)
    (f := fun i j h => ((endTelescope f).transition i j h).f) _ _ x

/-- A chain map intertwining the end actions induces a chain map of their
telescopes, applying it at every stage. -/
noncomputable def telescopeMap (φ : Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x)) :
    Hom (endTelescope f).colimit (endTelescope g).colimit where
  f := telescopeMapLin φ h
  comm := LinearMap.ext fun z => by
    obtain ⟨i, x, rfl⟩ := exists_incl_f' f z
    simp only [LinearMap.comp_apply]
    rw [← Hom.comm_apply, telescopeMapLin_incl, telescopeMapLin_incl,
      ← Hom.comm_apply, φ.comm_apply]
  deg_le p q := (endTelescope f).degree_le (p, q) _ fun i (x : A.V) hx => by
    change telescopeMapLin φ h ((telescopeIncl f i).f x) ∈ (endTelescope g).colimit.deg p q
    rw [telescopeMapLin_incl]
    exact (telescopeIncl g i).deg_le p q (φ.deg_le p q hx)

variable (φ : Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x))

theorem telescopeMap_incl (i : ℕ) (x : A.V) :
    (telescopeMap φ h).f ((telescopeIncl f i).f x) = (telescopeIncl g i).f (φ.f x) :=
  telescopeMapLin_incl φ h i x

theorem telescopeMap_mapH_incl (i : ℕ) (ξ : A.H) :
    (telescopeMap φ h).mapH ((telescopeIncl f i).mapH ξ) = (telescopeIncl g i).mapH (φ.mapH ξ) := by
  rw [← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr (telescopeMap_incl φ h i) ξ

/-- Telescope maps commute with the inverted end actions. -/
theorem telescopeMap_telescopeEnd (z : (endTelescope f).colimit.V) :
    (telescopeMap φ h).f ((telescopeEnd f).f z) = (telescopeEnd g).f ((telescopeMap φ h).f z) := by
  obtain ⟨i, x, rfl⟩ := exists_incl_f' f z
  rw [telescopeEnd_incl, telescopeMap_incl, telescopeMap_incl, telescopeEnd_incl, h]

theorem telescopeMap_mapH_telescopeEnd (η : (endTelescope f).colimit.H) :
    (telescopeMap φ h).mapH ((telescopeEnd f).mapH η) =
      (telescopeEnd g).mapH ((telescopeMap φ h).mapH η) := by
  rw [← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr (telescopeMap_telescopeEnd φ h) η

include h in
/-- The intertwining relation on cohomology, for every power of the actions. -/
theorem mapH_pow_intertwine (n : ℕ) (ξ : A.H) :
    φ.mapH ((f.mapH ^ n) ξ) = (g.mapH ^ n) (φ.mapH ξ) := by
  rw [← Hom.iter_mapH, ← Hom.iter_mapH, ← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr (iter_intertwine φ h n) ξ

end Map

section Functor

variable {A B C : GComplex k} {f : Hom A A} {g : Hom B B} {e : Hom C C}

/-- The telescope of the identity map is the identity. -/
theorem telescopeMap_id (z : (endTelescope f).colimit.V) :
    (telescopeMap (Hom.id A) (f := f) (g := f) (fun _ => rfl)).f z = z := by
  obtain ⟨i, x, rfl⟩ := exists_incl_f' f z
  exact telescopeMap_incl _ _ i x

/-- Telescope maps compose. -/
theorem telescopeMap_comp (ψ : Hom B C) (φ : Hom A B) (hψ : ∀ y, ψ.f (g.f y) = e.f (ψ.f y))
    (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x)) (z : (endTelescope f).colimit.V) :
    (telescopeMap (ψ.comp φ) (fun x => (congrArg ψ.f (hφ x)).trans (hψ (φ.f x)))).f z =
      (telescopeMap ψ hψ).f ((telescopeMap φ hφ).f z) := by
  obtain ⟨i, x, rfl⟩ := exists_incl_f' f z
  refine (telescopeMap_incl _ _ i x).trans ?_
  rw [telescopeMap_incl, telescopeMap_incl]
  rfl

/-- The inverted end action is the telescope map of the end action itself. -/
theorem telescopeEnd_eq_telescopeMap (z : (endTelescope f).colimit.V) :
    (telescopeEnd f).f z = (telescopeMap f (f := f) (g := f) (fun _ => rfl)).f z := by
  obtain ⟨i, x, rfl⟩ := exists_incl_f' f z
  rw [telescopeEnd_incl, telescopeMap_incl]

end Functor

/-! ### Local quasi-isomorphisms -/

section Local

variable {A B : GComplex k} {f : Hom A A} {g : Hom B B}
  (φ : Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x))

/-- Insertion at a later stage after applying a power of the action. -/
theorem telescopeIncl_mapH_iter (f : Hom A A) (i n : ℕ) (ξ : A.H) :
    (telescopeIncl f (i + n)).mapH ((f.mapH ^ n) ξ) = (telescopeIncl f i).mapH ξ := by
  rw [← Hom.iter_mapH, ← Hom.mapH_comp]
  exact Hom.mapH_congr (telescopeIncl_iter f i n) ξ

/-- A telescope map is injective on cohomology exactly when every class killed
by `φ` is killed by a power of `f`. -/
theorem telescopeMap_mapH_injective_iff :
    Function.Injective (telescopeMap φ h).mapH ↔
      ∀ ξ : A.H, φ.mapH ξ = 0 → ∃ n : ℕ, (f.mapH ^ n) ξ = 0 := by
  constructor
  · intro hinj ξ hξ
    rw [← telescopeIncl_mapH_eq_zero_iff f 0]
    apply hinj
    rw [telescopeMap_mapH_incl, hξ, map_zero, map_zero]
  · intro htor
    refine (injective_iff_map_eq_zero _).2 fun η hη => ?_
    obtain ⟨i, ξ, rfl⟩ := exists_telescopeIncl_mapH f η
    rw [telescopeMap_mapH_incl, telescopeIncl_mapH_eq_zero_iff] at hη
    obtain ⟨n, hn⟩ := hη
    rw [← mapH_pow_intertwine φ h] at hn
    obtain ⟨m, hm⟩ := htor _ hn
    rw [telescopeIncl_mapH_eq_zero_iff]
    exact ⟨m + n, by rwa [pow_add, mul_apply_eq_comp]⟩

/-- A telescope map is surjective on cohomology exactly when every class of
`B` becomes a `φ`-image after a power of `g`. -/
theorem telescopeMap_mapH_surjective_iff :
    Function.Surjective (telescopeMap φ h).mapH ↔
      ∀ η : B.H, ∃ (n : ℕ) (ξ : A.H), (g.mapH ^ n) η = φ.mapH ξ := by
  constructor
  · intro hsurj η
    obtain ⟨θ, hθ⟩ := hsurj ((telescopeIncl g 0).mapH η)
    obtain ⟨i, ξ, rfl⟩ := exists_telescopeIncl_mapH f θ
    rw [telescopeMap_mapH_incl, ← telescopeIncl_mapH_iter g 0 i η, Nat.zero_add,
      ← sub_eq_zero, ← map_sub, telescopeIncl_mapH_eq_zero_iff] at hθ
    obtain ⟨m, hm⟩ := hθ
    refine ⟨m + i, (f.mapH ^ m) ξ, ?_⟩
    rw [map_sub, sub_eq_zero, ← mul_apply_eq_comp (g.mapH ^ m) (g.mapH ^ i) η,
      ← pow_add] at hm
    rw [mapH_pow_intertwine φ h]
    exact hm.symm
  · intro hcok θ
    obtain ⟨i, η, rfl⟩ := exists_telescopeIncl_mapH g θ
    obtain ⟨n, ξ, hξ⟩ := hcok η
    refine ⟨(telescopeIncl f (i + n)).mapH ξ, ?_⟩
    rw [telescopeMap_mapH_incl, ← hξ, telescopeIncl_mapH_iter]

/-- A telescope map is a quasi-isomorphism exactly when the kernel and the
cokernel of `φ` on cohomology are torsion for the end actions (F l.3155–3179). -/
theorem telescopeMap_quasiIso_iff :
    (telescopeMap φ h).QuasiIso ↔
      (∀ ξ : A.H, φ.mapH ξ = 0 → ∃ n : ℕ, (f.mapH ^ n) ξ = 0) ∧
        ∀ η : B.H, ∃ (n : ℕ) (ξ : A.H), (g.mapH ^ n) η = φ.mapH ξ :=
  and_congr (telescopeMap_mapH_injective_iff φ h) (telescopeMap_mapH_surjective_iff φ h)

/-- Quasi-isomorphisms intertwining the end actions induce quasi-isomorphisms of
the telescopes. -/
theorem telescopeMap_quasiIso_of_quasiIso (hφ : φ.QuasiIso) : (telescopeMap φ h).QuasiIso := by
  refine (telescopeMap_quasiIso_iff φ h).2 ⟨fun ξ hξ => ⟨0, ?_⟩, fun η => ?_⟩
  · rw [pow_zero, one_apply_eq_self]
    exact hφ.1 (hξ.trans (map_zero _).symm)
  · obtain ⟨ξ, hξ⟩ := hφ.2 η
    exact ⟨0, ξ, by rw [pow_zero, one_apply_eq_self, hξ]⟩

end Local

/-! ### Already invertible end actions -/

/-- Insertion at stage zero is a quasi-isomorphism exactly when the end action
is already invertible on cohomology. -/
theorem telescopeIncl_zero_quasiIso_iff {A : GComplex k} (f : Hom A A) :
    (telescopeIncl f 0).QuasiIso ↔ Function.Bijective f.mapH := by
  have hcomm : (telescopeIncl f 0).mapH ∘ f.mapH =
      (telescopeEnd f).mapH ∘ (telescopeIncl f 0).mapH :=
    funext fun ξ => (telescopeEnd_mapH_incl f 0 ξ).symm
  constructor
  · intro hq
    have hb : Function.Bijective ((telescopeIncl f 0).mapH ∘ f.mapH) := by
      rw [hcomm]
      exact (telescopeEnd_mapH_bijective f).comp hq
    refine ⟨hb.1.of_comp, fun η => ?_⟩
    obtain ⟨ξ, hξ⟩ := hb.2 ((telescopeIncl f 0).mapH η)
    exact ⟨ξ, hq.1 hξ⟩
  · intro hb
    refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun θ => ?_⟩
    · rw [telescopeIncl_mapH_eq_zero_iff] at hξ
      obtain ⟨n, hn⟩ := hξ
      have hinj : Function.Injective (f.mapH ^ n) := by
        rw [FunLike.coe_pow_eq_iterate]
        exact hb.1.iterate n
      exact hinj (hn.trans (map_zero _).symm)
    · obtain ⟨i, η, rfl⟩ := exists_telescopeIncl_mapH f θ
      have hsurj : Function.Surjective (f.mapH ^ i) := by
        rw [FunLike.coe_pow_eq_iterate]
        exact hb.2.iterate i
      obtain ⟨ξ, rfl⟩ := hsurj η
      exact ⟨ξ, by rw [← telescopeIncl_mapH_iter f 0 i ξ, Nat.zero_add]⟩

end ExoticS4.GComplex

/-
Generator reduction in all degrees (node K.3m.split of `PLAN.md`, the split-generator part of
node K.3m of `blueprint/blueprint-F.md`; paper F, l.1328-1330).
-/
module

public import ExoticS4.Lib.Strict.Generators

/-!
# Restriction to split generators is an isomorphism in every degree

"For exact functors out of perfect categories it suffices to calculate their space of natural
transformations on full split-generating subcategories" (F l.1328-1330).

`Lib/Strict/Generators.lean` proves this in degrees `≤ 0` under the rigidity hypothesis. Here
the degree restriction and the rigidity hypothesis are removed. Let `C` be a linear category with
units, `ι : I → C.Obj` a family of generators, and `S a : Split u ι a` for every object `a`
(arrows `i_j : a → ι (g j)`, `p_j : ι (g j) → a` with `∑ p_j ∘ i_j = 1`). For a unital complex of
bimodules `M`:

* `LinCat.full C ι` is the full subcategory on the generators and `Coeff.restrict M ι` the
  restricted bimodule; `Coeff.restrictMap` is restriction of cochains to strings of generators,
  a map of Hochschild towers.
* `Coeff.extendMap` extends a cochain on strings of generators to all strings by conjugating
  every arrow through the splittings: `f ↦ i_{j'} ∘ f ∘ p_j`. It is a map of towers.
* `Coeff.htpy` is an explicit homotopy `h` with `δ h + h δ = 1 - E ∘ R` on every column,
  commuting with the internal differential: the `k`-th term inserts `p_j` after `k` conjugated
  arrows.
* `Coeff.exists_primitive_of_restrict`: a cocycle of the totalization over `C`, in any total
  degree, whose restriction to the generators is a coboundary, is a coboundary.
* `Coeff.exists_cocycle_of_restrict`: every cocycle of the totalization over the generators is,
  up to a coboundary, the restriction of a cocycle over `C`. The proof applies the homotopy of
  the first statement to the full subcategory itself, split by the same arrows.

No hypothesis on the cohomology of `M` and no projectivity of the arrow modules is needed. Cones
are not covered: this is split generation of an additive idempotent-complete category, as in
`Generators.lean`. Morita invariance for perfect hulls (cones) remains node K.3m.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam

variable {k : Type} [CommRing k]

/-! ### Maps of towers and homotopies -/

namespace Tower

/-- A map of towers: linear in each column, commuting with both differentials and preserving
the degree. -/
structure Map (T T' : Tower k) where
  /-- The components. -/
  f : ∀ s, T.E s →ₗ[k] T'.E s
  f_d : ∀ s x, f s (T.d s x) = T'.d s (f s x)
  f_δ : ∀ s x, f (s + 1) (T.δ s x) = T'.δ s (f s x)
  f_deg : ∀ s t, ∀ x ∈ T.deg s t, f s x ∈ T'.deg s t

variable {T T' : Tower k}

/-- The induced map of totalizations. -/
def Map.tot (F : Map T T') : T.Tot →ₗ[k] T'.Tot where
  toFun φ s := F.f s (φ s)
  map_add' φ ψ := by funext s; exact map_add (F.f s) _ _
  map_smul' c φ := by funext s; exact map_smul (F.f s) c _

@[simp] theorem Map.tot_apply (F : Map T T') (φ : T.Tot) (s : ℕ) : F.tot φ s = F.f s (φ s) :=
  rfl

theorem Map.tot_D (F : Map T T') (φ : T.Tot) : F.tot (T.D φ) = T'.D (F.tot φ) := by
  funext s
  rcases s with _ | s
  · simp only [Map.tot_apply, D_zero, F.f_d]
  · simp only [Map.tot_apply, D_succ, map_add, map_smul, F.f_d, F.f_δ]

theorem Map.tot_mem (F : Map T T') {n : ℤ} {φ : T.Tot} (hφ : φ ∈ T.totDeg n) :
    F.tot φ ∈ T'.totDeg n :=
  fun s => F.f_deg s _ _ (hφ s)

/-- A homotopy `h : E (s + 1) → E s` from a columnwise endomorphism `G` to the identity:
`h δ = 1 - G` on column `0` and `δ h + h δ = 1 - G` on column `s + 1`, with `h` commuting with
the vertical differential and preserving the degree. -/
structure Htpy (T : Tower k) (G : ∀ s, T.E s →ₗ[k] T.E s) where
  /-- The components. -/
  h : ∀ s, T.E (s + 1) →ₗ[k] T.E s
  h_d : ∀ s x, h s (T.d (s + 1) x) = T.d s (h s x)
  h_deg : ∀ s t, ∀ x ∈ T.deg (s + 1) t, h s x ∈ T.deg s t
  zero : ∀ x, h 0 (T.δ 0 x) = x - G 0 x
  succ : ∀ s x, T.δ s (h s x) + h (s + 1) (T.δ (s + 1) x) = x - G (s + 1) x

/-- **Homotopy.** If `G` is homotopic to the identity, then `φ - G φ` is a coboundary for every
cocycle `φ` of the totalization, in every total degree. -/
theorem Htpy.exists_primitive {G : ∀ s, T.E s →ₗ[k] T.E s} (H : Htpy T G) {n : ℤ}
    {φ : T.Tot} (hφ : φ ∈ T.totDeg n) (hD : T.D φ = 0) :
    ∃ ψ ∈ T.totDeg (n - 1), T.D ψ = fun s => φ s - G s (φ s) := by
  refine ⟨fun s => H.h s (φ (s + 1)), fun s => ?_, ?_⟩
  · have := H.h_deg s _ _ (hφ (s + 1))
    have e : n - ((s + 1 : ℕ) : ℤ) = n - 1 - s := by push_cast; ring
    rwa [e] at this
  · -- `δ (φ s) = (-1)^s d (φ (s + 1))`
    have key : ∀ s, T.δ s (φ s) = (sign s : k) • T.d (s + 1) (φ (s + 1)) := by
      intro s
      have h1 := congrFun hD (s + 1)
      simp only [D_succ, Pi.zero_apply] at h1
      have h2 : T.δ s (φ s) = -((sign (s + 1) : k) • T.d (s + 1) (φ (s + 1))) :=
        eq_neg_of_add_eq_zero_right h1
      rw [h2, sign_succ, neg_smul, neg_neg]
    funext s
    rcases s with _ | s
    · have e := H.zero (φ 0)
      rw [key 0, map_smul, H.h_d] at e
      simp only [sign, pow_zero, one_smul] at e
      rw [D_zero]
      exact e
    · have e := H.succ s (φ (s + 1))
      rw [key (s + 1), map_smul, H.h_d] at e
      rw [D_succ]
      exact (add_comm _ _).trans e

end Tower

/-! ### The full subcategory on the generators -/

variable {I : Type}

/-- The full subcategory of `C` on a family of objects. -/
abbrev LinCat.full (C : LinCat k) (ι : I → C.Obj) : LinCat k where
  Obj := I
  Hom i i' := C.Hom (ι i) (ι i')
  comp i i' i'' := C.comp (ι i) (ι i') (ι i'')
  assoc f g h := C.assoc f g h

variable {C : LinCat k}

/-- The units of the full subcategory. -/
abbrev LinCat.Units.full (u : C.Units) (ι : I → C.Obj) : (C.full ι).Units where
  one i := u.one (ι i)
  one_comp f := u.one_comp f
  comp_one f := u.comp_one f

/-- A splitting of a generator, read in the full subcategory on the generators. -/
abbrev Split.full {u : C.Units} {ι : I → C.Obj} {i : I} (S : Split u ι (ι i)) :
    Split (u.full ι) id i where
  J := S.J
  g := S.g
  i := S.i
  p := S.p
  sum := S.sum

namespace Fam

/-- The restriction of a family to the generators. -/
abbrev res (W : Fam C) (ι : I → C.Obj) : Fam (C.full ι) where
  X i := W.X (ι i)
  acg i := W.acg (ι i)
  mod i := W.mod (ι i)

variable {ι : I → C.Obj}

/-- The restriction of a map of families. -/
abbrev resHom {W W' : Fam C} (ρ : Hom W W') : Hom (W.res ι) (W'.res ι) := fun i => ρ (ι i)

/-- One step of restriction of cochains to strings of generators. -/
def resStep {W : Fam C} {V : Fam (C.full ι)} (ρ : ∀ i, W.X (ι i) →ₗ[k] V.X i) (i : I) :
    W.cofree.X (ι i) →ₗ[k] V.cofree.X i where
  toFun φ i' := (ρ i').comp (φ (ι i'))
  map_add' φ ψ := by funext i'; ext f; exact map_add (ρ i') _ _
  map_smul' c φ := by funext i'; ext f; exact map_smul (ρ i') c _

/-- Restriction of `s`-step cochains to strings of generators. -/
def resIter (W : Fam C) (ι : I → C.Obj) : ∀ s (i : I),
    (W.iter s).X (ι i) →ₗ[k] ((W.res ι).iter s).X i
  | 0 => fun _ => LinearMap.id
  | s + 1 => resStep (resIter W ι s)

theorem resIter_succ_apply (W : Fam C) (s : ℕ) {i : I} (φ : (W.iter (s + 1)).X (ι i)) (i' : I)
    (f : C.Hom (ι i) (ι i')) :
    resIter W ι (s + 1) i φ i' f = resIter W ι s i' (φ (ι i') f) := rfl

theorem resIter_iterMap {W W' : Fam C} (ρ : Hom W W') (s : ℕ) (i : I) (x : (W.iter s).X (ι i)) :
    resIter W' ι s i (iterMap ρ s (ι i) x) = iterMap (resHom ρ) s i (resIter W ι s i x) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => funext i'; ext f; exact ih i' _

theorem resIter_pre (W : Fam C) (s : ℕ) {i i' : I} (f : C.Hom (ι i) (ι i'))
    (φ : (W.iter (s + 1)).X (ι i)) :
    resIter W ι (s + 1) i' ((W.iter s).pre f φ) =
      ((W.res ι).iter s).pre (C := C.full ι) f (resIter W ι (s + 1) i φ) := rfl

theorem resIter_mem (W : Fam C) {S : ∀ a, Submodule k (W.X a)} (s : ℕ) :
    ∀ i, ∀ x ∈ iterSub S s (ι i),
      resIter W ι s i x ∈ iterSub (W := W.res ι) (fun i => S (ι i)) s i := by
  induction s with
  | zero => exact fun _ _ hx => hx
  | succ s ih => exact fun i x hx i' f => ih i' _ (hx (ι i') f)

theorem resStep_next {W : Fam C} {V : Fam (C.full ι)} {R : ∀ i, W.X (ι i) →ₗ[k] V.X i}
    (D : Hom W W.cofree) (D' : Hom V V.cofree)
    (h : ∀ i (x : W.X (ι i)), resStep R i (D (ι i) x) = D' i (R i x)) (i : I)
    (x : W.cofree.X (ι i)) :
    resStep (resStep R) i (next D (ι i) x) = next D' i (resStep R i x) := by
  funext i'; ext f : 1
  change resStep R i' (next D (ι i) x (ι i') f) = next D' i (resStep R i x) i' f
  rw [next_apply, next_apply, map_neg, map_add, h]
  rfl

end Fam

namespace Coeff

variable (M : Coeff C)

/-- The restriction of a complex of bimodules to the generators. -/
abbrev restrict (ι : I → C.Obj) : Coeff (C.full ι) where
  B i := (M.B (ι i)).res ι
  l i {b b'} := M.l (ι i) (b := ι b) (b' := ι b')
  r {a a'} b := M.r (a := ι a) (a' := ι a') (ι b)
  d i := fun i' => M.d (ι i) (ι i')
  deg i i' := M.deg (ι i) (ι i')
  l_l i _ _ _ g g' x := M.l_l (ι i) g g' x
  r_r b f f' x := M.r_r (ι b) f f' x
  l_r f g x := M.l_r f g x
  d_d i i' x := M.d_d (ι i) (ι i') x
  d_l i _ _ g x := M.d_l (ι i) g x
  d_r b f x := M.d_r (ι b) f x
  d_deg i i' t x hx := M.d_deg (ι i) (ι i') t x hx
  l_deg i _ _ g t x hx := M.l_deg (ι i) g t x hx
  r_deg b f t x hx := M.r_deg (ι b) f t x hx

variable {M} {u : C.Units} {ι : I → C.Obj}

theorem Unital.restrict (hu : M.Unital u) : (M.restrict ι).Unital (u.full ι) :=
  ⟨fun _ _ x => hu.l_one _ _ x, fun _ _ x => hu.r_one _ _ x⟩

variable (M)

theorem resIter_Ds (i : I) (s : ℕ) (i' : I) (x : ((M.B (ι i)).iter s).X (ι i')) :
    resIter (M.B (ι i)) ι (s + 1) i' (M.Ds (ι i) s (ι i') x) =
      (M.restrict ι).Ds i s i' (resIter (M.B (ι i)) ι s i' x) := by
  induction s generalizing i' with
  | zero => rfl
  | succ s ih => exact resStep_next (M.Ds (ι i) s) ((M.restrict ι).Ds i s) ih i' x

/-- **Restriction to the generators**, as a map of Hochschild towers. -/
def restrictMap (ι : I → C.Obj) : Tower.Map M.tower (M.restrict ι).tower where
  f s :=
    { toFun := fun φ i => resIter (M.B (ι i)) ι s i (φ (ι i))
      map_add' := fun φ ψ => by funext i; exact map_add (resIter _ ι s i) _ _
      map_smul' := fun c φ => by funext i; exact map_smul (resIter _ ι s i) c _ }
  f_d s φ := by
    funext i
    exact resIter_iterMap (M.d (ι i)) s i (φ (ι i))
  f_δ s φ := by
    funext i
    change resIter _ ι (s + 1) i (M.δ0 s φ (ι i) + M.δ1 s φ (ι i)) =
      (M.restrict ι).δ0 s _ i + (M.restrict ι).δ1 s _ i
    rw [map_add]
    congr 1
    · funext i'; ext f : 1
      exact resIter_iterMap (M.rho f) s i' (φ (ι i'))
    · exact M.resIter_Ds i s i (φ (ι i))
  f_deg s t φ hφ i := resIter_mem _ s i _ (hφ (ι i))

end Coeff

/-! ### Conjugation through the splittings -/

namespace Morita

variable {u : C.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a)

/-- Conjugation of an arrow through the splittings: `f ↦ i_{j'} ∘ f ∘ p_j`. -/
def arr {a a' : C.Obj} (j : (S a).J) (j' : (S a').J) :
    C.Hom a a' →ₗ[k] C.Hom (ι ((S a).g j)) (ι ((S a').g j')) :=
  (C.comp _ _ _ ((S a').i j')).comp ((C.comp _ _ _).flip ((S a).p j))

theorem arr_apply {a a' : C.Obj} (j : (S a).J) (j' : (S a').J) (f : C.Hom a a') :
    arr S j j' f = C.comp _ _ _ ((S a').i j') (C.comp _ _ _ f ((S a).p j)) := rfl

theorem sum_p_arr {a a' : C.Obj} (j : (S a).J) (f : C.Hom a a') :
    ∑ j', C.comp _ _ _ ((S a').p j') (arr S j j' f) = C.comp _ _ _ f ((S a).p j) := by
  have h : ∀ j', C.comp _ _ _ ((S a').p j') (arr S j j' f) =
      C.comp _ _ _ (C.comp _ _ _ ((S a').p j') ((S a').i j')) (C.comp _ _ _ f ((S a).p j)) :=
    fun j' => (C.assoc _ _ _).symm
  simp only [h]
  rw [← LinearMap.sum_apply, ← map_sum, (S a').sum, u.one_comp]

theorem sum_arr_i {a a' : C.Obj} (j' : (S a').J) (f : C.Hom a a') :
    ∑ j, C.comp _ _ _ (arr S j j' f) ((S a).i j) = C.comp _ _ _ ((S a').i j') f := by
  have h : ∀ j, C.comp _ _ _ (arr S j j' f) ((S a).i j) =
      C.comp _ _ _ ((S a').i j') (C.comp _ _ _ f (C.comp _ _ _ ((S a).p j) ((S a).i j))) := by
    intro j; simp only [arr_apply, C.assoc]
  simp only [h]
  rw [← map_sum, ← map_sum, (S a).sum, u.comp_one]

theorem sum_arr_arr {a a' a'' : C.Obj} (j : (S a).J) (j'' : (S a'').J) (f : C.Hom a a')
    (g : C.Hom a' a'') :
    ∑ j', C.comp _ _ _ (arr S j' j'' g) (arr S j j' f) = arr S j j'' (C.comp _ _ _ g f) := by
  have h : ∀ j', C.comp _ _ _ (arr S j' j'' g) (arr S j j' f) =
      C.comp _ _ _ ((S a'').i j'') (C.comp _ _ _ g
        (C.comp _ _ _ (C.comp _ _ _ ((S a').p j') ((S a').i j'))
          (C.comp _ _ _ f ((S a).p j)))) := by
    intro j'; simp only [arr_apply, C.assoc]
  simp only [h]
  rw [← map_sum, ← map_sum, ← LinearMap.sum_apply, ← map_sum, (S a').sum, u.one_comp, arr_apply,
    C.assoc]

theorem cofree_sum_apply {W : Fam C} {a : C.Obj} {J : Type} (t : Finset J)
    (φ : J → W.cofree.X a) (a' : C.Obj) : (∑ j ∈ t, φ j) a' = ∑ j ∈ t, φ j a' :=
  Finset.sum_apply a' t φ

/-- One step of the extension of cochains from strings of generators:
`(conjStep m ψ)(f) = ∑_{j'} m_{j'} (ψ (i_{j'} ∘ f ∘ p_j))`. -/
def conjStep {V : Fam (C.full ι)} {W : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a) (a : C.Obj) (j : (S a).J) :
    V.cofree.X ((S a).g j) →ₗ[k] W.cofree.X a where
  toFun ψ a' := ∑ j', (m a' j' ∘ₗ ψ ((S a').g j')) ∘ₗ arr S j j'
  map_add' ψ ψ' := by
    funext a'; ext f
    change (∑ j', (m a' j' ∘ₗ (ψ + ψ') ((S a').g j')) ∘ₗ arr S j j') f =
      (∑ j', (m a' j' ∘ₗ ψ ((S a').g j')) ∘ₗ arr S j j') f +
        (∑ j', (m a' j' ∘ₗ ψ' ((S a').g j')) ∘ₗ arr S j j') f
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, cofree_add_apply, LinearMap.add_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext a'; ext f
    change (∑ j', (m a' j' ∘ₗ (c • ψ) ((S a').g j')) ∘ₗ arr S j j') f =
      c • (∑ j', (m a' j' ∘ₗ ψ ((S a').g j')) ∘ₗ arr S j j') f
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, cofree_smul_apply, LinearMap.smul_apply,
      map_smul, Finset.smul_sum]

theorem conjStep_apply {V : Fam (C.full ι)} {W : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a) {a : C.Obj} (j : (S a).J)
    (ψ : V.cofree.X ((S a).g j)) (a' : C.Obj) (f : C.Hom a a') :
    conjStep S m a j ψ a' f = ∑ j', m a' j' (ψ ((S a').g j') (arr S j j' f)) := by
  change (∑ j', (m a' j' ∘ₗ ψ ((S a').g j')) ∘ₗ arr S j j') f = _
  rw [LinearMap.sum_apply]
  rfl

/-- One step of the mixed operator, on cochains starting at a generator:
`(tailStep m φ)(f) = ∑_{j'} m_{j'} (φ (i_{j'} ∘ f ∘ p_j))`. -/
def tailStep {W W' : Fam C}
    (m : ∀ a (j : (S a).J), W.X (ι ((S a).g j)) →ₗ[k] W'.X a) (a : C.Obj) (j : (S a).J) :
    W.cofree.X (ι ((S a).g j)) →ₗ[k] W'.cofree.X a where
  toFun φ a' := ∑ j', (m a' j' ∘ₗ φ (ι ((S a').g j'))) ∘ₗ arr S j j'
  map_add' φ ψ := by
    funext a'; ext f
    change (∑ j', (m a' j' ∘ₗ (φ + ψ) (ι ((S a').g j'))) ∘ₗ arr S j j') f =
      (∑ j', (m a' j' ∘ₗ φ (ι ((S a').g j'))) ∘ₗ arr S j j') f +
        (∑ j', (m a' j' ∘ₗ ψ (ι ((S a').g j'))) ∘ₗ arr S j j') f
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, cofree_add_apply, LinearMap.add_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext a'; ext f
    change (∑ j', (m a' j' ∘ₗ (c • φ) (ι ((S a').g j'))) ∘ₗ arr S j j') f =
      c • (∑ j', (m a' j' ∘ₗ φ (ι ((S a').g j'))) ∘ₗ arr S j j') f
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, cofree_smul_apply, LinearMap.smul_apply,
      map_smul, Finset.smul_sum]

theorem tailStep_apply {W W' : Fam C}
    (m : ∀ a (j : (S a).J), W.X (ι ((S a).g j)) →ₗ[k] W'.X a) {a : C.Obj} (j : (S a).J)
    (φ : W.cofree.X (ι ((S a).g j))) (a' : C.Obj) (f : C.Hom a a') :
    tailStep S m a j φ a' f = ∑ j', m a' j' (φ (ι ((S a').g j')) (arr S j j' f)) := by
  change (∑ j', (m a' j' ∘ₗ φ (ι ((S a').g j'))) ∘ₗ arr S j j') f = _
  rw [LinearMap.sum_apply]
  rfl

/-- Evaluation of the first arrow at `p_j`. -/
def ev (W : Fam C) (a : C.Obj) (j : (S a).J) : W.cofree.X (ι ((S a).g j)) →ₗ[k] W.X a where
  toFun φ := φ a ((S a).p j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_apply (W : Fam C) {a : C.Obj} (j : (S a).J) (φ : W.cofree.X (ι ((S a).g j))) :
    ev S W a j φ = φ a ((S a).p j) := rfl

/-- **Extension of cochains on strings of generators**, before the outer right action:
`conj ψ (f₁, …, f_s) = ∑ p_{j_s} · ψ (i_{j₁} f₁ p_{j}, …, i_{j_s} f_s p_{j_{s-1}})`. -/
def conj (W : Fam C) (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b') :
    ∀ s (a : C.Obj) (j : (S a).J), (((W.res ι).iter s).X ((S a).g j)) →ₗ[k] (W.iter s).X a
  | 0, a, j => l ((S a).p j)
  | s + 1, a, j => conjStep S (conj W l s) a j

/-- One step of the mixed operator: `ev - tailStep m`. -/
def mixStep {U : Fam C} (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a)
    (a : C.Obj) (j : (S a).J) : U.cofree.cofree.X (ι ((S a).g j)) →ₗ[k] U.cofree.X a :=
  ev S U.cofree a j - tailStep S m a j

/-- **The mixed operator** of the homotopy: the `k`-th term evaluates the `(k + 1)`-st arrow at
`p_{j_k}` after conjugating the first `k` arrows. -/
def mix (W : Fam C) : ∀ s (a : C.Obj) (j : (S a).J),
    ((W.iter (s + 1)).X (ι ((S a).g j))) →ₗ[k] (W.iter s).X a
  | 0, a, j => ev S W a j
  | s + 1, a, j => mixStep S (U := W.iter s) (mix W s) a j

/-! #### Naturality -/

theorem conjStep_natural {V V' : Fam (C.full ι)} {W W' : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a)
    (m' : ∀ a (j : (S a).J), V'.X ((S a).g j) →ₗ[k] W'.X a) (ρV : Hom V V') (ρW : Hom W W')
    (h : ∀ a j x, m' a j (ρV _ x) = ρW a (m a j x)) (a : C.Obj) (j : (S a).J)
    (ψ : V.cofree.X ((S a).g j)) :
    conjStep S m' a j (cofreeMap ρV _ ψ) = cofreeMap ρW a (conjStep S m a j ψ) := by
  funext a'; ext f
  simp only [conjStep_apply, cofreeMap_apply, h, map_sum]

theorem tailStep_natural {W W' W₁ W₁' : Fam C}
    (m : ∀ a (j : (S a).J), W.X (ι ((S a).g j)) →ₗ[k] W'.X a)
    (m' : ∀ a (j : (S a).J), W₁.X (ι ((S a).g j)) →ₗ[k] W₁'.X a) (ρ : Hom W W₁)
    (ρ' : Hom W' W₁') (h : ∀ a j x, m' a j (ρ _ x) = ρ' a (m a j x)) (a : C.Obj) (j : (S a).J)
    (φ : W.cofree.X (ι ((S a).g j))) :
    tailStep S m' a j (cofreeMap ρ _ φ) = cofreeMap ρ' a (tailStep S m a j φ) := by
  funext a'; ext f
  simp only [tailStep_apply, cofreeMap_apply, h, map_sum]

theorem conj_iterMap {W W' : Fam C} (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (l' : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W'.X b →ₗ[k] W'.X b') (ρ : Hom W W')
    (hρ : ∀ b b' (g : C.Hom b b') x, ρ b' (l g x) = l' g (ρ b x)) (s : ℕ) :
    ∀ a (j : (S a).J) (ψ : (((W.res ι).iter s).X ((S a).g j))),
      conj S W' l' s a j (iterMap (resHom ρ) s _ ψ) = iterMap ρ s a (conj S W l s a j ψ) := by
  induction s with
  | zero => exact fun a j ψ => (hρ _ _ _ ψ).symm
  | succ s ih => exact conjStep_natural S _ _ _ _ ih

theorem mixStep_natural {U U' : Fam C}
    (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a)
    (m' : ∀ a (j : (S a).J), U'.cofree.X (ι ((S a).g j)) →ₗ[k] U'.X a) (ρ : Hom U U')
    (h : ∀ a j x, m' a j (cofreeMap ρ _ x) = ρ a (m a j x)) (a : C.Obj) (j : (S a).J)
    (φ : U.cofree.cofree.X (ι ((S a).g j))) :
    mixStep S m' a j (cofreeMap (cofreeMap ρ) _ φ) = cofreeMap ρ a (mixStep S m a j φ) := by
  simp only [mixStep, LinearMap.sub_apply, map_sub, tailStep_natural S m m' _ _ h]
  rfl

theorem mix_iterMap {W W' : Fam C} (ρ : Hom W W') (s : ℕ) :
    ∀ a (j : (S a).J) (φ : (W.iter (s + 1)).X (ι ((S a).g j))),
      mix S W' s a j (iterMap ρ (s + 1) _ φ) = iterMap ρ s a (mix S W s a j φ) := by
  induction s with
  | zero => exact fun _ _ _ => rfl
  | succ s ih => exact mixStep_natural S _ _ _ ih

theorem conjStep_mem {V : Fam (C.full ι)} {W : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a) {T' : ∀ i, Submodule k (V.X i)}
    {T : ∀ a, Submodule k (W.X a)} (h : ∀ a j, ∀ x ∈ T' ((S a).g j), m a j x ∈ T a)
    (a : C.Obj) (j : (S a).J) (ψ : V.cofree.X ((S a).g j)) (hψ : ψ ∈ cofreeSub T' _) :
    conjStep S m a j ψ ∈ cofreeSub T a := by
  intro a' f
  rw [conjStep_apply]
  exact sum_mem fun j' _ => h a' j' _ (hψ _ _)

theorem tailStep_mem {W W' : Fam C}
    (m : ∀ a (j : (S a).J), W.X (ι ((S a).g j)) →ₗ[k] W'.X a) {T' : ∀ a, Submodule k (W.X a)}
    {T : ∀ a, Submodule k (W'.X a)} (h : ∀ a j, ∀ x ∈ T' (ι ((S a).g j)), m a j x ∈ T a)
    (a : C.Obj) (j : (S a).J) (φ : W.cofree.X (ι ((S a).g j))) (hφ : φ ∈ cofreeSub T' _) :
    tailStep S m a j φ ∈ cofreeSub T a := by
  intro a' f
  rw [tailStep_apply]
  exact sum_mem fun j' _ => h a' j' _ (hφ _ _)

theorem conj_mem (W : Fam C) (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    {T : ∀ a, Submodule k (W.X a)} (hl : ∀ b b' (g : C.Hom b b'), ∀ x ∈ T b, l g x ∈ T b')
    (s : ℕ) : ∀ a (j : (S a).J), ∀ ψ ∈ iterSub (W := W.res ι) (fun i => T (ι i)) s ((S a).g j),
      conj S W l s a j ψ ∈ iterSub T s a := by
  induction s with
  | zero => exact fun a j ψ hψ => hl _ _ _ ψ hψ
  | succ s ih => exact fun a j ψ hψ => conjStep_mem S _ ih a j ψ hψ

theorem mix_mem (W : Fam C) {T : ∀ a, Submodule k (W.X a)} (s : ℕ) :
    ∀ a (j : (S a).J), ∀ φ ∈ iterSub T (s + 1) (ι ((S a).g j)),
      mix S W s a j φ ∈ iterSub T s a := by
  induction s with
  | zero => exact fun a j φ hφ => hφ a _
  | succ s ih =>
    exact fun a j φ hφ => sub_mem (hφ a _) (tailStep_mem S _ ih a j φ hφ)

/-! #### Precomposition -/

theorem conjStep_pre {V : Fam (C.full ι)} {W : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a) {a a' : C.Obj} (j : (S a).J)
    (f : C.Hom a a') (ψ : V.cofree.X ((S a).g j)) :
    W.pre f (conjStep S m a j ψ) =
      ∑ j', conjStep S m a' j' (V.pre (C := C.full ι) (arr S j j' f) ψ) := by
  funext a''; ext g
  rw [cofree_sum_apply, LinearMap.sum_apply, pre_apply, conjStep_apply]
  simp only [conjStep_apply, pre_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j'' _ => ?_
  rw [← map_sum, ← map_sum]
  congr 2
  exact (sum_arr_arr S j j'' f g).symm

theorem tailStep_pre {W W' : Fam C}
    (m : ∀ a (j : (S a).J), W.X (ι ((S a).g j)) →ₗ[k] W'.X a) {a a' : C.Obj} (j : (S a).J)
    (f : C.Hom a a') (φ : W.cofree.X (ι ((S a).g j))) :
    ∑ j', tailStep S m a' j' (W.pre (arr S j j' f) φ) = W'.pre f (tailStep S m a j φ) := by
  funext a''; ext g
  rw [cofree_sum_apply, LinearMap.sum_apply, pre_apply, tailStep_apply]
  simp only [tailStep_apply, pre_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j'' _ => ?_
  rw [← map_sum, ← map_sum]
  congr 2
  exact sum_arr_arr S j j'' f g

theorem ev_pre (W : Fam C) {a a' : C.Obj} (j : (S a).J) (f : C.Hom a a')
    (φ : W.cofree.cofree.X (ι ((S a).g j))) :
    ∑ j', ev S W.cofree a' j' (W.cofree.pre (arr S j j' f) φ) =
      φ a' (C.comp _ _ _ f ((S a).p j)) := by
  simp only [ev_apply, pre_apply]
  rw [← map_sum, sum_p_arr]

theorem cofree_sub_apply {W : Fam C} {a : C.Obj} (φ ψ : W.cofree.X a) (a' : C.Obj) :
    (φ - ψ) a' = φ a' - ψ a' := rfl

theorem mixStep_eq {U : Fam C} (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a)
    {a : C.Obj} (j : (S a).J) (φ : U.cofree.cofree.X (ι ((S a).g j))) :
    mixStep S m a j φ = φ a ((S a).p j) - tailStep S m a j φ := rfl

theorem mixStep_apply {U : Fam C}
    (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a) {a : C.Obj} (j : (S a).J)
    (φ : U.cofree.cofree.X (ι ((S a).g j))) (a' : C.Obj) (f : C.Hom a a') :
    mixStep S m a j φ a' f =
      φ a ((S a).p j) a' f - ∑ j', m a' j' (φ (ι ((S a').g j')) (arr S j j' f)) := by
  rw [mixStep_eq, cofree_sub_apply, LinearMap.sub_apply, tailStep_apply]

theorem conjStep_resStep {V : Fam (C.full ι)} {W W' : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a) (R : ∀ i, W'.X (ι i) →ₗ[k] V.X i)
    {a : C.Obj} (j : (S a).J) (φ : W'.cofree.X (ι ((S a).g j))) :
    conjStep S m a j (resStep R _ φ) = tailStep S (fun a j => m a j ∘ₗ R _) a j φ := by
  funext a'; ext f
  rw [conjStep_apply, tailStep_apply]
  rfl

/-! #### The differential -/

theorem conjStep_next {V : Fam (C.full ι)} {W : Fam C}
    (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a) (D : Hom W W.cofree)
    (D' : Hom V V.cofree) (h : ∀ a j x, D a (m a j x) = conjStep S m a j (D' _ x))
    (a : C.Obj) (j : (S a).J) (ψ : V.cofree.X ((S a).g j)) :
    next D a (conjStep S m a j ψ) = conjStep S (conjStep S m) a j (next D' _ ψ) := by
  funext a'; ext f : 1
  rw [next_apply, conjStep_pre, conjStep_apply, conjStep_apply, map_sum]
  simp only [next_apply, h, map_neg, map_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]

theorem mixStep_zero (W : Fam C) (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (D : Hom W W.cofree) (hD : ∀ b b' (g : C.Hom b b') (x : W.X b), D b x b' g = -l g x)
    (a : C.Obj) (j : (S a).J) (φ : W.cofree.X (ι ((S a).g j))) :
    D a (ev S W a j φ) + mixStep S (ev S W) a j (next D _ φ) =
      -tailStep S (fun a j => l ((S a).p j)) a j φ := by
  funext a'; ext f : 1
  rw [cofree_add_apply, LinearMap.add_apply, cofree_neg_apply, LinearMap.neg_apply, hD,
    mixStep_eq, cofree_sub_apply, LinearMap.sub_apply, tailStep_apply, tailStep_apply, ev_apply,
    next_apply]
  simp only [ev_apply, next_apply, cofree_neg_apply, cofree_add_apply, LinearMap.neg_apply,
    LinearMap.add_apply, pre_apply, hD, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have e : ∑ j', φ a' (C.comp _ _ _ ((S a').p j') (arr S j j' f)) =
      φ a' (C.comp _ _ _ f ((S a).p j)) := by
    rw [← map_sum, sum_p_arr]
  rw [e]
  abel

theorem mixStep_next {U : Fam C} (D : Hom U U.cofree)
    (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a)
    (P : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.cofree.X a)
    (h : ∀ a j φ, D a (m a j φ) + mixStep S m a j (next D _ φ) = -P a j φ)
    (a : C.Obj) (j : (S a).J) (φ : U.cofree.cofree.X (ι ((S a).g j))) :
    next D a (mixStep S m a j φ) + mixStep S (mixStep S m) a j (next (next D) _ φ) =
      -tailStep S P a j φ := by
  funext a'; ext f : 1
  have h1 : ∀ j', mixStep S m a' j' (next D _ (φ (ι ((S a').g j')) (arr S j j' f))) =
      -P a' j' (φ (ι ((S a').g j')) (arr S j j' f)) -
        D a' (m a' j' (φ (ι ((S a').g j')) (arr S j j' f))) := fun j' => by
    rw [← h]; abel
  have h2 : ∑ j', φ a' (C.comp _ _ _ ((S a').p j') (arr S j j' f)) =
      φ a' (C.comp _ _ _ f ((S a).p j)) := by
    rw [← map_sum, sum_p_arr]
  have h3 := tailStep_pre S m j f φ
  have h4 : ∀ j', mixStep S m a' j' (U.cofree.pre (arr S j j' f) φ) =
      φ a' (C.comp _ _ _ ((S a').p j') (arr S j j' f)) -
        tailStep S m a' j' (U.cofree.pre (arr S j j' f) φ) := fun _ => rfl
  rw [cofree_add_apply, LinearMap.add_apply, cofree_neg_apply, LinearMap.neg_apply, next_apply,
    mixStep_eq S m j φ, mixStep_eq S (mixStep S m) j, cofree_sub_apply, LinearMap.sub_apply,
    cofree_sub_apply, LinearMap.sub_apply]
  simp only [next_apply, cofree_neg_apply, cofree_add_apply, LinearMap.neg_apply,
    LinearMap.add_apply, pre_apply, tailStep_apply, map_neg, map_add, map_sub, map_sum, h1, h4,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, h3]
  abel

theorem conj_succ_apply (W : Fam C) (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (s : ℕ) {a : C.Obj} (j : (S a).J) (ψ : ((W.res ι).iter (s + 1)).X ((S a).g j)) (a' : C.Obj)
    (f : C.Hom a a') :
    conj S W l (s + 1) a j ψ a' f = ∑ j', conj S W l s a' j' (ψ ((S a').g j') (arr S j j' f)) :=
  conjStep_apply S _ j ψ a' f

theorem conj_zero_next (W : Fam C) (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (D : Hom W W.cofree) (hD : ∀ b b' (g : C.Hom b b') (x : W.X b), D b x b' g = -l g x)
    (D' : Hom (W.res ι) (W.res ι).cofree)
    (hD' : ∀ i i' (g : C.Hom (ι i) (ι i')) (x : W.X (ι i)), D' i x i' g = -l g x)
    (hl : ∀ b b' b'' (g : C.Hom b b') (g' : C.Hom b' b'') (x : W.X b),
      l g' (l g x) = l (C.comp _ _ _ g' g) x)
    (a : C.Obj) (j : (S a).J) (ψ : W.X (ι ((S a).g j))) :
    D a (l ((S a).p j) ψ) = conjStep S (V := W.res ι) (fun a j => l ((S a).p j)) a j (D' _ ψ) := by
  funext a'; ext f : 1
  rw [hD, conjStep_apply]
  simp only [hD', map_neg, hl, Finset.sum_neg_distrib, neg_inj]
  rw [← LinearMap.sum_apply, ← map_sum, sum_p_arr]

theorem resIter_conj (W : Fam C) (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (s : ℕ) : ∀ (i0 : I) (j : (S (ι i0)).J) (χ : ((W.res ι).iter s).X ((S (ι i0)).g j)),
      resIter W ι s i0 (conj S W l s (ι i0) j χ) =
        conj (fun i => (S (ι i)).full) (W.res ι) (fun {i i'} => l (b := ι i) (b' := ι i')) s i0 j
          (resIter (W.res ι) id s ((S (ι i0)).g j) χ) := by
  induction s with
  | zero => exact fun _ _ _ => rfl
  | succ s ih =>
    intro i0 j χ
    funext i'; ext f : 1
    rw [resIter_succ_apply, conj_succ_apply, conj_succ_apply, map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [resIter_succ_apply]
    exact ih i' j' _

end Morita

namespace Coeff

open Morita

variable (M : Coeff C) {u : C.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a)

theorem rho_zero {a a' : C.Obj} : M.rho (0 : C.Hom a a') = 0 := by
  funext b; exact map_zero (M.r b)

theorem iterMap_rho_comp {a a' a'' : C.Obj} (f : C.Hom a a') (f' : C.Hom a' a'') (s : ℕ)
    (b : C.Obj) (x : ((M.B a'').iter s).X b) :
    iterMap (M.rho f) s b (iterMap (M.rho f') s b x) =
      iterMap (M.rho (C.comp _ _ _ f' f)) s b x := by
  rw [iterMap_comp_apply, M.rho_rho]

theorem iterMap_rho_sum {a a' : C.Obj} {J : Type} (t : Finset J) (F : J → C.Hom a a') (s : ℕ)
    (b : C.Obj) (x : ((M.B a').iter s).X b) :
    ∑ j ∈ t, iterMap (M.rho (F j)) s b x = iterMap (M.rho (∑ j ∈ t, F j)) s b x := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, M.rho_zero, iterMap_zero]; rfl
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, M.rho_add, iterMap_add]; rfl

theorem iterMap_id (W : Fam C) (s : ℕ) (b : C.Obj) (x : (W.iter s).X b) :
    iterMap (fun b => (LinearMap.id : W.X b →ₗ[k] W.X b)) s b x = x := by
  induction s generalizing b with
  | zero => rfl
  | succ s ih => funext b'; ext f; exact ih _ _

variable {M} in
theorem iterMap_rho_one (hu : M.Unital u) (a : C.Obj) (s : ℕ) (b : C.Obj)
    (x : ((M.B a).iter s).X b) : iterMap (M.rho (u.one a)) s b x = x := by
  have : M.rho (u.one a) = fun b => LinearMap.id := by
    funext b; ext x; exact hu.r_one _ _ x
  rw [this, iterMap_id]

theorem iterMap_d_rho {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    iterMap (M.d a) s b (iterMap (M.rho f) s b x) =
      iterMap (M.rho f) s b (iterMap (M.d a') s b x) := by
  rw [iterMap_comp_apply, iterMap_comp_apply]
  congr 2
  funext b; ext x; exact M.d_r b f x

theorem iter_succ_sum_apply (W : Fam C) (s : ℕ) {a : C.Obj} {J : Type} (t : Finset J)
    (F : J → (W.iter (s + 1)).X a) (a' : C.Obj) (f : C.Hom a a') :
    (∑ j ∈ t, F j) a' f = ∑ j ∈ t, F j a' f := by
  have h : ∀ F : J → (W.iter s).cofree.X a, (∑ j ∈ t, F j) a' f = ∑ j ∈ t, F j a' f :=
    fun F => by rw [cofree_sum_apply, LinearMap.sum_apply]
  exact h F

theorem iter_succ_add_apply (W : Fam C) (s : ℕ) {a : C.Obj} (x y : (W.iter (s + 1)).X a)
    (a' : C.Obj) (f : C.Hom a a') : (x + y) a' f = x a' f + y a' f := rfl

theorem iterMap_succ_apply {W W' : Fam C} (ρ : Hom W W') (s : ℕ) {b : C.Obj}
    (x : (W.iter (s + 1)).X b) (b' : C.Obj) (g : C.Hom b b') :
    iterMap ρ (s + 1) b x b' g = iterMap ρ s b' (x b' g) := rfl

theorem mix_succ_apply (W : Fam C) (s : ℕ) {a : C.Obj} (j : (S a).J)
    (φ : (W.iter (s + 2)).X (ι ((S a).g j))) (a' : C.Obj) (f : C.Hom a a') :
    mix S W (s + 1) a j φ a' f =
      φ a ((S a).p j) a' f - ∑ j', mix S W s a' j' (φ (ι ((S a').g j')) (arr S j j' f)) :=
  mixStep_apply S (U := W.iter s) (mix S W s) j φ a' f

theorem restrict_rho {i i' : I} (e : C.Hom (ι i) (ι i')) :
    (M.restrict ι).rho (C := C.full ι) e = resHom (M.rho e) := rfl

theorem sum_rho_arr {a a' : C.Obj} (f : C.Hom a a') (s : ℕ)
    (v : ∀ j' : (S a').J, ((M.B (ι ((S a').g j'))).iter s).X a') :
    ∑ j, iterMap (M.rho ((S a).i j)) s a' (∑ j', iterMap (M.rho (arr S j j' f)) s a' (v j')) =
      iterMap (M.rho f) s a' (∑ j', iterMap (M.rho ((S a').i j')) s a' (v j')) := by
  simp only [map_sum, M.iterMap_rho_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [M.iterMap_rho_sum, sum_arr_i]

theorem conj_rho {i i' : I} (e : C.Hom (ι i) (ι i')) (s : ℕ) (a : C.Obj) (j : (S a).J)
    (ψ : (((M.B (ι i')).res ι).iter s).X ((S a).g j)) :
    conj S (M.B (ι i)) (M.l (ι i)) s a j (iterMap (resHom (M.rho e)) s _ ψ) =
      iterMap (M.rho e) s a (conj S (M.B (ι i')) (M.l (ι i')) s a j ψ) :=
  conj_iterMap S _ _ _ (fun _ _ g x => (M.l_r e g x).symm) s a j ψ

theorem conj_d (i : I) (s : ℕ) (a : C.Obj) (j : (S a).J)
    (ψ : (((M.B (ι i)).res ι).iter s).X ((S a).g j)) :
    conj S (M.B (ι i)) (M.l (ι i)) s a j (iterMap (resHom (M.d (ι i))) s _ ψ) =
      iterMap (M.d (ι i)) s a (conj S (M.B (ι i)) (M.l (ι i)) s a j ψ) :=
  conj_iterMap S _ _ _ (fun _ _ g x => M.d_l _ g x) s a j ψ

theorem conj_Ds (i0 : I) (s : ℕ) : ∀ (a : C.Obj) (j : (S a).J)
    (ψ : (((M.restrict ι).B i0).iter s).X ((S a).g j)),
    M.Ds (ι i0) s a (conj S (M.B (ι i0)) (M.l (ι i0)) s a j ψ) =
      conj S (M.B (ι i0)) (M.l (ι i0)) (s + 1) a j ((M.restrict ι).Ds i0 s _ ψ) := by
  induction s with
  | zero =>
    exact fun a j ψ => conj_zero_next S (M.B (ι i0)) (M.l (ι i0)) (M.D0 (ι i0))
      (fun _ _ _ _ => rfl) ((M.restrict ι).D0 i0) (fun _ _ _ _ => rfl)
      (fun _ _ _ g g' x => M.l_l _ g g' x) a j ψ
  | succ s ih => exact conjStep_next S _ (M.Ds (ι i0) s) ((M.restrict ι).Ds i0 s) ih

/-- Extension after restriction, on one generator: `conj ∘ resIter`. -/
def ext0 (i0 : I) (s : ℕ) (a : C.Obj) (j : (S a).J) :
    ((M.B (ι i0)).iter s).X (ι ((S a).g j)) →ₗ[k] ((M.B (ι i0)).iter s).X a :=
  conj S (M.B (ι i0)) (M.l (ι i0)) s a j ∘ₗ resIter (M.B (ι i0)) ι s ((S a).g j)

theorem ext0_succ (i0 : I) (s : ℕ) (a : C.Obj) (j : (S a).J)
    (φ : ((M.B (ι i0)).iter (s + 1)).X (ι ((S a).g j))) :
    M.ext0 S i0 (s + 1) a j φ = tailStep S (M.ext0 S i0 s) a j φ :=
  conjStep_resStep S (conj S (M.B (ι i0)) (M.l (ι i0)) s) (resIter (M.B (ι i0)) ι s) j φ

theorem mix_Ds (i0 : I) (s : ℕ) : ∀ (a : C.Obj) (j : (S a).J)
    (φ : ((M.B (ι i0)).iter (s + 1)).X (ι ((S a).g j))),
    M.Ds (ι i0) s a (mix S (M.B (ι i0)) s a j φ) +
        mix S (M.B (ι i0)) (s + 1) a j (M.Ds (ι i0) (s + 1) _ φ) =
      -M.ext0 S i0 (s + 1) a j φ := by
  induction s with
  | zero =>
    intro a j φ
    rw [ext0_succ]
    exact mixStep_zero S (M.B (ι i0)) (M.l (ι i0)) (M.D0 (ι i0)) (fun _ _ _ _ => rfl) a j φ
  | succ s ih =>
    intro a j φ
    rw [ext0_succ]
    exact mixStep_next S (M.Ds (ι i0) s) (mix S _ s) (M.ext0 S i0 (s + 1)) ih a j φ

/-! ### The extension map and the homotopy -/

/-- Extension of cochains from strings of generators, one column. -/
def extCol (s : ℕ) : (M.restrict ι).Col s →ₗ[k] M.Col s where
  toFun ψ a := ∑ j, iterMap (M.rho ((S a).i j)) s a
    (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j)))
  map_add' ψ ψ' := by
    funext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]
    exact congrArg _ (map_add _ _ _)
  map_smul' c ψ := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]
    exact congrArg _ (map_smul _ _ _)

theorem extCol_apply (s : ℕ) (ψ : (M.restrict ι).Col s) (a : C.Obj) :
    M.extCol S s ψ a = ∑ j, iterMap (M.rho ((S a).i j)) s a
      (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j))) := rfl

theorem extCol_δ1 (s : ℕ) (ψ : (M.restrict ι).Col s) :
    M.extCol S (s + 1) ((M.restrict ι).δ1 s ψ) = M.δ1 s (M.extCol S s ψ) := by
  funext a
  change ∑ j, iterMap (M.rho ((S a).i j)) (s + 1) a (conj S (M.B (ι ((S a).g j))) (M.l _) (s + 1)
      a j ((M.restrict ι).Ds _ s _ (ψ ((S a).g j)))) =
    M.Ds a s a (∑ j, iterMap (M.rho ((S a).i j)) s a
      (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j))))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_Ds, M.Ds_iterMap _ (M.D0_rho _) s]

theorem extCol_δ0 (s : ℕ) (ψ : (M.restrict ι).Col s) :
    M.extCol S (s + 1) ((M.restrict ι).δ0 s ψ) = M.δ0 s (M.extCol S s ψ) := by
  funext a
  have key : ∀ (a' : C.Obj) (f : C.Hom a a'),
      M.extCol S (s + 1) ((M.restrict ι).δ0 s ψ) a a' f =
        iterMap (M.rho f) s a' (M.extCol S s ψ a') := by
    intro a' f
    rw [extCol_apply, iter_succ_sum_apply]
    simp only [iterMap_succ_apply]
    erw [Finset.sum_congr rfl fun j _ =>
      congrArg (iterMap _ s a') (conj_succ_apply S _ _ s j _ a' f)]
    simp only [(M.restrict ι).δ0_apply, restrict_rho, conj_rho]
    rw [extCol_apply]
    exact M.sum_rho_arr S f s _
  funext a'; ext f : 1
  exact key a' f

/-- **Extension from the generators**, as a map of Hochschild towers. -/
def extendMap : Tower.Map (M.restrict ι).tower M.tower where
  f := M.extCol S
  f_d s ψ := by
    change (M.restrict ι).Col s at ψ
    funext a
    change ∑ j, iterMap (M.rho ((S a).i j)) s a (conj S (M.B (ι ((S a).g j))) (M.l _) s a j
        (iterMap (resHom (M.d (ι ((S a).g j)))) s _ (ψ ((S a).g j)))) =
      iterMap (M.d a) s a (∑ j, iterMap (M.rho ((S a).i j)) s a
        (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j))))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_d, M.iterMap_d_rho]
  f_δ s ψ := by
    change (M.restrict ι).Col s at ψ
    change M.extCol S (s + 1) ((M.restrict ι).δ0 s ψ + (M.restrict ι).δ1 s ψ) =
      M.δ0 s (M.extCol S s ψ) + M.δ1 s (M.extCol S s ψ)
    rw [map_add, extCol_δ0, extCol_δ1]
  f_deg s t ψ hψ a :=
    sum_mem fun j _ => iterMap_mem (M.rho _) (fun b x hx => M.r_deg b _ t x hx) s a _
      (conj_mem S _ _ (fun _ _ g x hx => M.l_deg _ g t x hx) s a j _ (hψ _))

/-- The homotopy, one column: `h φ = ∑_j φ(…) evaluated at `p_j` after conjugation, acted on by
`i_j`. -/
def htpyCol (s : ℕ) : M.Col (s + 1) →ₗ[k] M.Col s where
  toFun φ a := ∑ j, iterMap (M.rho ((S a).i j)) s a
    (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j))))
  map_add' φ ψ := by
    funext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]
    exact congrArg _ (map_add _ _ _)
  map_smul' c φ := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]
    exact congrArg _ (map_smul _ _ _)

theorem htpyCol_apply (s : ℕ) (φ : M.Col (s + 1)) (a : C.Obj) :
    M.htpyCol S s φ a = ∑ j, iterMap (M.rho ((S a).i j)) s a
      (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j)))) := rfl

theorem htpyCol_δ1 (s : ℕ) (φ : M.Col (s + 1)) :
    M.δ1 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ1 (s + 1) φ) =
      -M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ) := by
  funext a
  change M.Ds a s a (∑ j, iterMap (M.rho ((S a).i j)) s a
      (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j))))) +
    ∑ j, iterMap (M.rho ((S a).i j)) (s + 1) a (mix S (M.B (ι ((S a).g j))) (s + 1) a j
      (M.Ds _ (s + 1) _ (φ (ι ((S a).g j))))) =
    -∑ j, iterMap (M.rho ((S a).i j)) (s + 1) a (M.ext0 S ((S a).g j) (s + 1) a j
      (φ (ι ((S a).g j))))
  rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.Ds_iterMap _ (M.D0_rho _) s, ← map_add, M.mix_Ds S, map_neg]

variable {M} in
theorem htpyCol_δ0 (hu : M.Unital u) (s : ℕ) (φ : M.Col (s + 1)) :
    M.δ0 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ0 (s + 1) φ) = φ := by
  funext a
  rw [Pi.add_apply, htpyCol_apply]
  funext a'; ext f : 1
  rw [iter_succ_add_apply, iter_succ_sum_apply, δ0_apply]
  simp only [iterMap_succ_apply, mix_succ_apply, δ0_apply, map_sub, Finset.sum_sub_distrib,
    M.iterMap_rho_comp, mix_iterMap]
  rw [M.iterMap_rho_sum, (S a).sum, iterMap_rho_one hu, M.sum_rho_arr S f s, htpyCol_apply]
  abel

variable {M} in
/-- **The homotopy** `δ h + h δ = 1 - E ∘ R` on the Hochschild tower over `C`. -/
def htpy (hu : M.Unital u) :
    Tower.Htpy M.tower (fun s => (M.extendMap S).f s ∘ₗ (M.restrictMap ι).f s) where
  h := M.htpyCol S
  h_d s φ := by
    change M.Col (s + 1) at φ
    funext a
    change ∑ j, iterMap (M.rho ((S a).i j)) s a (mix S (M.B (ι ((S a).g j))) s a j
        (iterMap (M.d (ι ((S a).g j))) (s + 1) _ (φ (ι ((S a).g j))))) =
      iterMap (M.d a) s a (∑ j, iterMap (M.rho ((S a).i j)) s a
        (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j)))))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mix_iterMap, M.iterMap_d_rho]
  h_deg s t φ hφ a :=
    sum_mem fun j _ => iterMap_mem (M.rho _) (fun b x hx => M.r_deg b _ t x hx) s a _
      (mix_mem S _ s a j _ (hφ _))
  zero φ := by
    change ∀ a, (M.B a).X a at φ
    funext a
    change ∑ j, M.r a ((S a).i j) (M.r a ((S a).p j) (φ a) +
        -M.l (ι ((S a).g j)) ((S a).p j) (φ (ι ((S a).g j)))) =
      φ a - ∑ j, M.r a ((S a).i j) (M.l (ι ((S a).g j)) ((S a).p j) (φ (ι ((S a).g j))))
    simp only [map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, M.r_r]
    rw [← LinearMap.sum_apply, ← map_sum, (S a).sum, hu.r_one, sub_eq_add_neg]
  succ s φ := by
    change M.Col (s + 1) at φ
    have h0 := htpyCol_δ0 S hu s φ
    have h1 := M.htpyCol_δ1 S s φ
    change M.δ s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ (s + 1) φ) =
      φ - M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ)
    calc M.δ s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ (s + 1) φ)
        = (M.δ0 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ0 (s + 1) φ)) +
            (M.δ1 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ1 (s + 1) φ)) := by
          simp only [δ, LinearMap.add_apply, map_add]; abel
      _ = φ + -M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ) := by rw [h0, h1]
      _ = _ := (sub_eq_add_neg _ _).symm

/-! ### Generator reduction in all degrees -/

variable {M} in
include S in
/-- **Generator reduction, uniqueness, in every degree.** A cocycle of the Hochschild tower over
`C`, of any total degree, whose restriction to the generators is a coboundary there, is a
coboundary. -/
theorem exists_primitive_of_restrict (hu : M.Unital u) {n : ℤ} {φ : M.tower.Tot}
    (hφ : φ ∈ M.tower.totDeg n) (hD : M.tower.D φ = 0) {ψ : (M.restrict ι).tower.Tot}
    (hψ : ψ ∈ (M.restrict ι).tower.totDeg (n - 1))
    (hR : (M.restrictMap ι).tot φ = (M.restrict ι).tower.D ψ) :
    ∃ χ ∈ M.tower.totDeg (n - 1), M.tower.D χ = φ := by
  obtain ⟨η, hη, e⟩ := (htpy S hu).exists_primitive hφ hD
  refine ⟨η + (M.extendMap S).tot ψ, add_mem hη ((M.extendMap S).tot_mem hψ), ?_⟩
  rw [map_add, e, ← (M.extendMap S).tot_D, ← hR]
  funext s
  simp only [Pi.add_apply, Tower.Map.tot_apply, LinearMap.comp_apply, sub_add_cancel]

theorem restrict_extend (s : ℕ) (ψ : (M.restrict ι).Col s) :
    (M.restrictMap ι).f s ((M.extendMap S).f s ψ) =
      ((M.restrict ι).extendMap (fun i => (S (ι i)).full)).f s
        (((M.restrict ι).restrictMap id).f s ψ) := by
  funext i0
  change resIter (M.B (ι i0)) ι s i0 (∑ j, iterMap (M.rho ((S (ι i0)).i j)) s (ι i0)
      (conj S (M.B (ι ((S (ι i0)).g j))) (M.l _) s (ι i0) j (ψ ((S (ι i0)).g j)))) =
    ∑ j, iterMap (resHom (M.rho ((S (ι i0)).i j))) s i0
      (conj (fun i => (S (ι i)).full) ((M.B (ι ((S (ι i0)).g j))).res ι)
        (fun {i i'} => M.l (ι ((S (ι i0)).g j)) (b := ι i) (b' := ι i')) s i0 j
        (resIter ((M.B (ι ((S (ι i0)).g j))).res ι) id s _ (ψ ((S (ι i0)).g j))))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resIter_iterMap, resIter_conj]

variable {M} in
include S in
/-- **Generator reduction, existence, in every degree.** Every cocycle of the Hochschild tower
over the generators is, up to a coboundary, the restriction of a cocycle over `C`. -/
theorem exists_cocycle_of_restrict (hu : M.Unital u) {n : ℤ} {ψ : (M.restrict ι).tower.Tot}
    (hψ : ψ ∈ (M.restrict ι).tower.totDeg n) (hD : (M.restrict ι).tower.D ψ = 0) :
    ∃ φ ∈ M.tower.totDeg n, M.tower.D φ = 0 ∧
      ∃ χ ∈ (M.restrict ι).tower.totDeg (n - 1),
        (M.restrictMap ι).tot φ = ψ + (M.restrict ι).tower.D χ := by
  obtain ⟨η, hη, e⟩ := (htpy (fun i => (S (ι i)).full) hu.restrict).exists_primitive hψ hD
  refine ⟨(M.extendMap S).tot ψ, (M.extendMap S).tot_mem hψ, ?_, -η, neg_mem hη, ?_⟩
  · rw [← Tower.Map.tot_D, hD, map_zero]
  · rw [map_neg, e]
    funext s
    simp only [Tower.Map.tot_apply, Pi.add_apply, Pi.neg_apply, LinearMap.comp_apply, neg_sub,
      add_sub_cancel]
    exact M.restrict_extend S s (ψ s)

end Coeff

end ExoticS4.Strict

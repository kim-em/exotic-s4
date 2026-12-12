/-
Morita invariance for perfect hulls with infinitely many objects over a dg source (node
K.3m.infhull of `PLAN.md`, towards node K.3m of `blueprint/blueprint-F.md`; paper F,
l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGHullShift

/-!
# Morita invariance for arbitrary perfect hulls

`DGCoeff.restrictMap_cohomology_bijective_perfectHull_of_finite` (`Lib/Strict/DGHullShift.lean`)
needs finitely many objects, since the step results add one object at a time. This file removes
the finiteness: if every object of `C` lies in the perfect hull `InHull u ι` of the generators,
restriction to `ι` is bijective on cohomology of the transformation tower in every degree, for
any (possibly infinite) set of objects.

The tower over `C` is the inverse limit of the towers over the full subcategories on sets of
objects `S` (a string of objects lies in some `S`), and the transition maps are surjective on
totalizations (extension by zero, `Fam.extIter`). We run Zorn's lemma on partial solutions: a
set `S` of objects containing the generators together with a global cochain `ψ` that solves the
problem on strings in `S` (`DGCoeff.Agree`, agreement on strings in `S`). Chains have upper
bounds by gluing along the union (`Fam.glue`: a string lies in one member of the chain). A
maximal partial solution is defined on all objects: one more object `x` is added through the
one-object step (`DGCoeff.AddInv`, from `DGCoeff.addInv_of_inHull`) and the two lifting lemmas
`Tower.Map.lift_cocycle_step`, `Tower.Map.lift_primitive_step` (a restriction that is bijective
on cohomology and split surjective on totalizations lifts cocycles and primitives exactly).

## Main results

* `DGCoeff.restrictMap_cohomology_bijective_range`: restriction from `C` to the full
  subcategory on the set of generators, given that adding any object does not change
  cohomology;
* `DGCoeff.restrictMap_cohomology_bijective_of_addInv`: the same for the family `ι`;
* `DGCoeff.restrictMap_cohomology_bijective_inHull`: **Morita invariance for perfect hulls**, in
  every degree, for a unital bimodule with identities of degree `0`, when every object of `C` is
  in the perfect hull of `ι` (no finiteness).
-/

@[expose] public section

namespace ExoticS4.Strict

variable {k : Type} [CommRing k] {I : Type}

/-! ### Lifting along restrictions that are bijective on cohomology -/

namespace Tower

variable {T T' : Tower k}

/-- A cocycle whose image is a coboundary is a coboundary, for a map injective on cohomology. -/
theorem Map.exists_primitive_of_injective (F : Map T T') {n : ℤ}
    (hF : Function.Injective (F.cohomology n)) {φ : T.Tot} (hφ : φ ∈ T.totDeg n)
    (hD : T.D φ = 0) {ψ : T'.Tot} (hψ : ψ ∈ T'.totDeg (n - 1)) (he : F.tot φ = T'.D ψ) :
    ∃ χ ∈ T.totDeg (n - 1), T.D χ = φ := by
  let c : T.cycles n := ⟨φ, Submodule.mem_inf.mpr ⟨hφ, LinearMap.mem_ker.mpr hD⟩⟩
  have h0 : F.cohomology n (T.classOf c) = F.cohomology n 0 := by
    rw [map_zero, Map.cohomology_classOf]
    exact (T'.classOf_eq_zero_iff _).mpr ⟨ψ, hψ, he.symm⟩
  exact (T.classOf_eq_zero_iff c).mp (hF h0)

/-- A cocycle of the target is, up to a coboundary, the image of a cocycle, for a map surjective
on cohomology. -/
theorem Map.exists_cocycle_of_surjective (F : Map T T') {n : ℤ}
    (hF : Function.Surjective (F.cohomology n)) {ψ : T'.Tot} (hψ : ψ ∈ T'.totDeg n)
    (hD : T'.D ψ = 0) :
    ∃ φ ∈ T.totDeg n, T.D φ = 0 ∧ ∃ χ ∈ T'.totDeg (n - 1), F.tot φ = ψ + T'.D χ := by
  obtain ⟨c, hc⟩ := hF (T'.classOf ⟨ψ, Submodule.mem_inf.mpr ⟨hψ, LinearMap.mem_ker.mpr hD⟩⟩)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp φ.prop
  change T'.classOf (F.cyclesMap n φ) = T'.classOf _ at hc
  obtain ⟨χ, hχ, e⟩ := (T'.classOf_eq_iff _ _).mp hc
  exact ⟨φ, h1, LinearMap.mem_ker.mp h2, χ, hχ, (sub_eq_iff_eq_add').mp e.symm⟩

variable {A B B' : Tower k}

theorem D_mem_totDeg_sub {T : Tower k} {n : ℤ} {φ : T.Tot} (h : φ ∈ T.totDeg (n - 1)) :
    T.D φ ∈ T.totDeg n := by
  have := T.D_mem_totDeg h
  rwa [sub_add_cancel] at this

/-- **Lifting cocycles.** Let `r : A → B`, `q : B → B'` be maps of towers, `q` surjective on
cohomology, with sections of `r` and of `q ∘ r` on totalizations preserving degrees. If `ψ` is a
cochain of `A` whose image in `B'` is a cocycle, some `ψ'` has the same image in `B'` and its
image in `B` is a cocycle. -/
theorem Map.lift_cocycle_step (r : Map A B) (q : Map B B') {n : ℤ}
    (hq : Function.Surjective (q.cohomology n)) (eB : B.Tot → A.Tot)
    (heB : ∀ w, r.tot (eB w) = w) (heBd : ∀ m w, w ∈ B.totDeg m → eB w ∈ A.totDeg m)
    (eB' : B'.Tot → A.Tot) (heB' : ∀ w, q.tot (r.tot (eB' w)) = w)
    (heB'd : ∀ m w, w ∈ B'.totDeg m → eB' w ∈ A.totDeg m) {ψ : A.Tot} (hψ : ψ ∈ A.totDeg n)
    (hD : B'.D (q.tot (r.tot ψ)) = 0) :
    ∃ ψ' ∈ A.totDeg n, B.D (r.tot ψ') = 0 ∧ q.tot (r.tot ψ') = q.tot (r.tot ψ) := by
  obtain ⟨w, hw, hDw, y, hy, he⟩ :=
    q.exists_cocycle_of_surjective hq (q.tot_mem (r.tot_mem hψ)) hD
  refine ⟨eB w - A.D (eB' y), sub_mem (heBd n w hw) (D_mem_totDeg_sub (heB'd _ y hy)), ?_, ?_⟩
  · rw [map_sub, heB, r.tot_D, map_sub, hDw, B.D_D, sub_zero]
  · rw [map_sub, map_sub, heB, r.tot_D, q.tot_D, heB', he, add_sub_cancel_right]

/-- **Lifting primitives.** With `r`, `q` as in `Tower.Map.lift_cocycle_step`, `q` bijective on
cohomology in degrees `n` and `n - 1`: if `φ` is a cocycle of `A` and the image of `D γ` in `B'`
is the image of `φ`, some `γ'` with the same image in `B'` has `D γ'` with the image of `φ` in
`B`. -/
theorem Map.lift_primitive_step (r : Map A B) (q : Map B B') {n : ℤ}
    (hqi : Function.Injective (q.cohomology n))
    (hqs : Function.Surjective (q.cohomology (n - 1))) (eB : B.Tot → A.Tot)
    (heB : ∀ w, r.tot (eB w) = w) (heBd : ∀ m w, w ∈ B.totDeg m → eB w ∈ A.totDeg m)
    (eB' : B'.Tot → A.Tot) (heB' : ∀ w, q.tot (r.tot (eB' w)) = w)
    (heB'd : ∀ m w, w ∈ B'.totDeg m → eB' w ∈ A.totDeg m) {φ : A.Tot} (hφ : φ ∈ A.totDeg n)
    (hDφ : A.D φ = 0) {γ : A.Tot} (hγ : γ ∈ A.totDeg (n - 1))
    (he : q.tot (r.tot (A.D γ)) = q.tot (r.tot φ)) :
    ∃ γ' ∈ A.totDeg (n - 1), r.tot (A.D γ') = r.tot φ ∧ q.tot (r.tot γ') = q.tot (r.tot γ) := by
  have hc : r.tot (φ - A.D γ) ∈ B.totDeg n := r.tot_mem (sub_mem hφ (D_mem_totDeg_sub hγ))
  have hDc : B.D (r.tot (φ - A.D γ)) = 0 := by
    rw [← r.tot_D, map_sub, hDφ, A.D_D, sub_zero, map_zero]
  have hqc : q.tot (r.tot (φ - A.D γ)) = B'.D 0 := by
    rw [map_zero, map_sub, map_sub, he, sub_self]
  obtain ⟨κ, hκ, hDκ⟩ := q.exists_primitive_of_injective hqi hc hDc (zero_mem _) hqc
  have hDqκ : B'.D (q.tot κ) = 0 := by rw [← q.tot_D, hDκ, hqc, map_zero]
  obtain ⟨w, hw, hDw, y, hy, hwe⟩ := q.exists_cocycle_of_surjective hqs (q.tot_mem hκ) hDqκ
  have hκ'd : κ - w + B.D (r.tot (eB' y)) ∈ B.totDeg (n - 1) :=
    add_mem (sub_mem hκ hw) (D_mem_totDeg_sub (r.tot_mem (heB'd _ y hy)))
  have hDκ' : B.D (κ - w + B.D (r.tot (eB' y))) = r.tot (φ - A.D γ) := by
    rw [map_add, map_sub, hDκ, hDw, B.D_D, sub_zero, add_zero]
  have hqκ' : q.tot (κ - w + B.D (r.tot (eB' y))) = 0 := by
    rw [map_add, map_sub, hwe, q.tot_D, heB']
    abel
  refine ⟨γ + eB (κ - w + B.D (r.tot (eB' y))), add_mem hγ (heBd _ _ hκ'd), ?_, ?_⟩
  · rw [map_add, map_add, r.tot_D (eB _), heB, hDκ', map_sub]
    abel
  · rw [map_add, map_add, heB, hqκ', add_zero]

end Tower

/-! ### Agreement on strings, gluing and extension by zero -/

namespace Fam

variable {C : LinCat k}

/-- Two `s`-step cochains at `a` agree on all strings `a → a₁ → ⋯ → a_s` with `a₁, …, a_s` in
`S`. -/
def AgreeIter (W : Fam C) (S : Set C.Obj) : ∀ s (a : C.Obj), (W.iter s).X a → (W.iter s).X a → Prop
  | 0 => fun _ x y => x = y
  | s + 1 => fun a x y => ∀ a' ∈ S, ∀ f : C.Hom a a', AgreeIter W S s a' (x a' f) (y a' f)

variable {W : Fam C} {S T : Set C.Obj}

theorem AgreeIter.refl : ∀ s a (x : (W.iter s).X a), AgreeIter W S s a x x
  | 0 => fun _ _ => rfl
  | s + 1 => fun _ x a' _ f => AgreeIter.refl s a' (x a' f)

theorem AgreeIter.symm : ∀ {s a} {x y : (W.iter s).X a}, AgreeIter W S s a x y →
    AgreeIter W S s a y x
  | 0, _, _, _, h => Eq.symm h
  | _ + 1, _, _, _, h => fun a' ha' f => AgreeIter.symm (h a' ha' f)

theorem AgreeIter.trans : ∀ {s a} {x y z : (W.iter s).X a}, AgreeIter W S s a x y →
    AgreeIter W S s a y z → AgreeIter W S s a x z
  | 0, _, _, _, _, h, h' => Eq.trans h h'
  | _ + 1, _, _, _, _, h, h' => fun a' ha' f => AgreeIter.trans (h a' ha' f) (h' a' ha' f)

theorem AgreeIter.mono (hST : S ⊆ T) : ∀ {s a} {x y : (W.iter s).X a}, AgreeIter W T s a x y →
    AgreeIter W S s a x y
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => fun a' ha' f => AgreeIter.mono hST (h a' (hST ha') f)

theorem AgreeIter.eq_of_univ : ∀ {s a} {x y : (W.iter s).X a}, AgreeIter W Set.univ s a x y →
    x = y
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => funext fun a' => LinearMap.ext fun f =>
    AgreeIter.eq_of_univ (h a' trivial f)

/-- Agreement on strings in `S` is equality after restriction to the full subcategory on `S`. -/
theorem agreeIter_iff (S : Set C.Obj) : ∀ s (a : S) (x y : (W.iter s).X a),
    AgreeIter W S s a x y ↔
      resIter W (Subtype.val : S → C.Obj) s a x = resIter W (Subtype.val : S → C.Obj) s a y
  | 0 => fun _ _ _ => Iff.rfl
  | s + 1 => fun _ x y =>
    ⟨fun h => funext fun i' => LinearMap.ext fun f =>
        (agreeIter_iff S s i' (x i' f) (y i' f)).mp (h i' i'.property f),
      fun h a' ha' f => (agreeIter_iff S s ⟨a', ha'⟩ (x a' f) (y a' f)).mpr
        (congrArg (fun z => z ⟨a', ha'⟩ f) h)⟩

/-- Agreement on the union of a directed family of sets. -/
theorem agreeIter_sUnion {c : Set (Set C.Obj)} (hn : c.Nonempty) (hc : DirectedOn (· ⊆ ·) c) :
    ∀ s a (A : Set C.Obj) (x y : (W.iter s).X a), A.Finite → A ⊆ ⋃₀ c →
      (∀ T ∈ c, A ⊆ T → AgreeIter W T s a x y) → AgreeIter W (⋃₀ c) s a x y
  | 0 => fun _ A _ _ hA hAc h => by
    obtain ⟨T, hT, hAT⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hn hc hA hAc
    exact h T hT hAT
  | s + 1 => fun _ A x y hA hAc h a' ha' f =>
    agreeIter_sUnion hn hc s a' (insert a' A) (x a' f) (y a' f) (hA.insert a')
      (Set.insert_subset ha' hAc) fun T hT hAT =>
        h T hT ((Set.subset_insert _ _).trans hAT) a' (hAT (Set.mem_insert _ _)) f

/-- **Gluing.** Given cochains `F p` indexed by `p : P` and a choice `pick A` of an index for
each set of objects, the value on a string is the value of `F (pick A)`, where `A` is the set of
objects of the string (with the objects `A` already visited). -/
noncomputable def glue {P : Type} (pick : Set C.Obj → P) :
    ∀ s (a : C.Obj), Set C.Obj → ((P → (W.iter s).X a) →ₗ[k] (W.iter s).X a)
  | 0 => fun _ A => LinearMap.proj (pick A)
  | s + 1 => fun _ A =>
    { toFun := fun F a' =>
        { toFun := fun f => glue pick s a' (insert a' A) (fun p => F p a' f)
          map_add' := fun f g => by
            rw [show (fun p => F p a' (f + g)) = (fun p => F p a' f) + (fun p => F p a' g) from
              funext fun p => map_add (F p a') f g, map_add]
          map_smul' := fun c f => by
            rw [show (fun p => F p a' (c • f)) = c • (fun p => F p a' f) from
              funext fun p => map_smul (F p a') c f, map_smul]
            rfl }
      map_add' := fun F G => by
        funext a'; ext f
        exact map_add (glue pick s a' (insert a' A)) (fun p => F p a' f) (fun p => G p a' f)
      map_smul' := fun c F => by
        funext a'; ext f
        exact map_smul (glue pick s a' (insert a' A)) c (fun p => F p a' f) }

/-- The glued cochain agrees with each `F p` on strings in `σ p`, if the `F p` are compatible
and `pick` picks indices among `c` containing the given set when possible. -/
theorem agreeIter_glue {P : Type} (σ : P → Set C.Obj) (c : Set P) (pick : Set C.Obj → P)
    (hpick : ∀ A, ∀ q ∈ c, A ⊆ σ q → pick A ∈ c ∧ A ⊆ σ (pick A)) :
    ∀ s a (A : Set C.Obj) (F : P → (W.iter s).X a),
      (∀ q ∈ c, ∀ r ∈ c, A ⊆ σ q → A ⊆ σ r → AgreeIter W (σ q ∩ σ r) s a (F q) (F r)) →
        ∀ p ∈ c, A ⊆ σ p → AgreeIter W (σ p) s a (F p) (glue pick s a A F)
  | 0 => fun _ A F hF p hp hA => by
    obtain ⟨h1, h2⟩ := hpick A p hp hA
    exact hF p hp _ h1 hA h2
  | s + 1 => fun _ A F hF p hp hA a' ha' f =>
    agreeIter_glue σ c pick hpick s a' (insert a' A) (fun q => F q a' f)
      (fun q hq r hr hq' hr' => hF q hq r hr ((Set.subset_insert _ _).trans hq')
        ((Set.subset_insert _ _).trans hr') a'
        ⟨hq' (Set.mem_insert _ _), hr' (Set.mem_insert _ _)⟩ f)
      p hp (Set.insert_subset ha' hA)

open Classical in
/-- The underlying function of `Fam.extStep`. -/
noncomputable def extFun {V : Fam (C.full (Subtype.val : S → C.Obj))}
    (e : ∀ i : S, V.X i →ₗ[k] W.X i.val) (a : S) (φ : V.cofree.X a) : W.cofree.X a.val :=
  fun a' => if h : a' ∈ S then (e ⟨a', h⟩).comp (φ ⟨a', h⟩) else 0

theorem extFun_of_mem {V : Fam (C.full (Subtype.val : S → C.Obj))}
    (e : ∀ i : S, V.X i →ₗ[k] W.X i.val) {a : S} (φ : V.cofree.X a) {a' : C.Obj} (h : a' ∈ S) :
    extFun e a φ a' = (e ⟨a', h⟩).comp (φ ⟨a', h⟩) :=
  dite_eq_left h

theorem extFun_of_not_mem {V : Fam (C.full (Subtype.val : S → C.Obj))}
    (e : ∀ i : S, V.X i →ₗ[k] W.X i.val) {a : S} (φ : V.cofree.X a) {a' : C.Obj} (h : a' ∉ S) :
    extFun e a φ a' = 0 :=
  dite_eq_right h

/-- One step of extension by zero: a one-step cochain on the full subcategory on `S`, extended
by zero to the objects outside `S`. -/
noncomputable def extStep {V : Fam (C.full (Subtype.val : S → C.Obj))}
    (e : ∀ i : S, V.X i →ₗ[k] W.X i.val) (a : S) : V.cofree.X a →ₗ[k] W.cofree.X a.val where
  toFun := extFun e a
  map_add' φ ψ := by
    funext a'
    change extFun e a (φ + ψ) a' = extFun e a φ a' + extFun e a ψ a'
    by_cases h : a' ∈ S
    · rw [extFun_of_mem e _ h, extFun_of_mem e _ h, extFun_of_mem e _ h]
      exact LinearMap.comp_add _ _ _
    · rw [extFun_of_not_mem e _ h, extFun_of_not_mem e _ h, extFun_of_not_mem e _ h, add_zero]
  map_smul' c φ := by
    funext a'
    change extFun e a (c • φ) a' = c • extFun e a φ a'
    by_cases h : a' ∈ S
    · rw [extFun_of_mem e _ h, extFun_of_mem e _ h]
      exact LinearMap.comp_smul _ _ _
    · rw [extFun_of_not_mem e _ h, extFun_of_not_mem e _ h, smul_zero]

theorem extStep_of_mem {V : Fam (C.full (Subtype.val : S → C.Obj))}
    (e : ∀ i : S, V.X i →ₗ[k] W.X i.val) {a : S} (φ : V.cofree.X a) {a' : C.Obj} (h : a' ∈ S) :
    extStep e a φ a' = (e ⟨a', h⟩).comp (φ ⟨a', h⟩) :=
  extFun_of_mem e φ h

theorem extStep_of_not_mem {V : Fam (C.full (Subtype.val : S → C.Obj))}
    (e : ∀ i : S, V.X i →ₗ[k] W.X i.val) {a : S} (φ : V.cofree.X a) {a' : C.Obj} (h : a' ∉ S) :
    extStep e a φ a' = 0 :=
  extFun_of_not_mem e φ h

variable (W S) in
/-- **Extension by zero** of cochains on the full subcategory on a set of objects `S`. -/
noncomputable def extIter :
    ∀ s (a : S), ((W.res (Subtype.val : S → C.Obj)).iter s).X a →ₗ[k] (W.iter s).X a.val
  | 0 => fun _ => LinearMap.id
  | s + 1 => extStep (extIter s)

theorem extIter_succ_of_mem (s : ℕ) {a : S}
    (x : ((W.res (Subtype.val : S → C.Obj)).iter (s + 1)).X a) {a' : C.Obj} (h : a' ∈ S)
    (f : C.Hom a a') : extIter W S (s + 1) a x a' f = extIter W S s ⟨a', h⟩ (x ⟨a', h⟩ f) :=
  congrArg (fun g => g f) (extStep_of_mem (W := W.iter s)
    (V := (W.res (Subtype.val : S → C.Obj)).iter s)
    (extIter W S s) x h)

theorem extIter_succ_of_not_mem (s : ℕ) {a : S}
    (x : ((W.res (Subtype.val : S → C.Obj)).iter (s + 1)).X a) {a' : C.Obj} (h : a' ∉ S) :
    extIter W S (s + 1) a x a' = 0 :=
  extStep_of_not_mem (W := W.iter s) (V := (W.res (Subtype.val : S → C.Obj)).iter s)
    (extIter W S s) x h

theorem resIter_extIter : ∀ s (a : S) (x : ((W.res (Subtype.val : S → C.Obj)).iter s).X a),
    resIter W (Subtype.val : S → C.Obj) s a (extIter W S s a x) = x
  | 0 => fun _ _ => rfl
  | s + 1 => fun a x => funext fun i' => LinearMap.ext fun f => by
    change resIter W Subtype.val s i' (extIter W S (s + 1) a x i'.val f) = x i' f
    rw [extIter_succ_of_mem s x i'.property]
    exact resIter_extIter s i' (x i' f)

end Fam

open Fam

namespace DGLinCat

variable {C : DGLinCat k} {W : Fam C.toLinCat} (D : ∀ a, ℤ → Submodule k (W.X a))

theorem glue_deg {P : Type} (pick : Set C.Obj → P) :
    ∀ s a t (A : Set C.Obj) (F : P → (W.iter s).X a), (∀ A', F (pick A') ∈ iterDeg D s a t) →
      glue pick s a A F ∈ iterDeg D s a t
  | 0 => fun _ _ A _ h => h A
  | s + 1 => fun _ t A F h a' p f hf =>
    glue_deg pick s a' (p + t) (insert a' A) (fun q => F q a' f) fun A' => h A' a' p f hf

theorem extIter_deg (S : Set C.Obj) : ∀ s (a : S) t x,
    x ∈ iterDeg (C := C.full (Subtype.val : S → C.Obj)) (fun i => D i.val) s a t →
      extIter W S s a x ∈ iterDeg D s a.val t
  | 0 => fun _ _ _ hx => hx
  | s + 1 => fun a t x hx a' p f hf => by
    by_cases h : a' ∈ S
    · rw [extIter_succ_of_mem s x h]
      exact extIter_deg S s ⟨a', h⟩ (p + t) _ (hx ⟨a', h⟩ p f hf)
    · rw [extIter_succ_of_not_mem s x h]
      exact zero_mem _

end DGLinCat

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) {u : C.toLinCat.Units}

/-! ### Agreement of cochains of the tower on strings in a set of objects -/

/-- Two cochains of the totalization agree on all strings of objects of `S`. -/
def Agree (S : Set C.Obj) (φ ψ : M.tower.Tot) : Prop :=
  ∀ s, ∀ a ∈ S, AgreeIter (M.B a) S s a (φ s a) (ψ s a)

variable {M}

theorem Agree.refl {S : Set C.Obj} (φ : M.tower.Tot) : M.Agree S φ φ :=
  fun s a _ => AgreeIter.refl s a _

theorem Agree.symm {S : Set C.Obj} {φ ψ : M.tower.Tot} (h : M.Agree S φ ψ) : M.Agree S ψ φ :=
  fun s a ha => (h s a ha).symm

theorem Agree.trans {S : Set C.Obj} {φ ψ χ : M.tower.Tot} (h : M.Agree S φ ψ)
    (h' : M.Agree S ψ χ) : M.Agree S φ χ :=
  fun s a ha => (h s a ha).trans (h' s a ha)

theorem Agree.mono {S T : Set C.Obj} (hST : S ⊆ T) {φ ψ : M.tower.Tot} (h : M.Agree T φ ψ) :
    M.Agree S φ ψ :=
  fun s a ha => (h s a (hST ha)).mono hST

theorem Agree.eq_of_univ {φ ψ : M.tower.Tot} (h : M.Agree Set.univ φ ψ) : φ = ψ :=
  funext fun s => funext fun a => (h s a trivial).eq_of_univ

variable (M) in
/-- Agreement on strings in `S` is equality after restriction to the full subcategory on `S`. -/
theorem agree_iff (S : Set C.Obj) (φ ψ : M.tower.Tot) :
    M.Agree S φ ψ ↔ (M.restrictMap (Subtype.val : S → C.Obj)).tot φ =
      (M.restrictMap (Subtype.val : S → C.Obj)).tot ψ :=
  ⟨fun h => funext fun s => funext fun i => (agreeIter_iff S s i _ _).mp (h s i i.property),
    fun h s a ha => (agreeIter_iff S s ⟨a, ha⟩ _ _).mpr
      (congrFun (congrFun h s) ⟨a, ha⟩)⟩

theorem Agree.D {S : Set C.Obj} {φ ψ : M.tower.Tot} (h : M.Agree S φ ψ) :
    M.Agree S (M.tower.D φ) (M.tower.D ψ) := by
  rw [agree_iff] at h ⊢
  rw [Tower.Map.tot_D, Tower.Map.tot_D, h]

/-- Agreement on the union of a nonempty directed family of sets. -/
theorem agree_sUnion {c : Set (Set C.Obj)} (hn : c.Nonempty) (hc : DirectedOn (· ⊆ ·) c)
    {φ ψ : M.tower.Tot} (h : ∀ T ∈ c, M.Agree T φ ψ) : M.Agree (⋃₀ c) φ ψ :=
  fun s a ha => agreeIter_sUnion hn hc s a {a} _ _ (Set.finite_singleton a)
    (Set.singleton_subset_iff.mpr ha) fun T hT hA => h T hT s a (hA rfl)

/-! ### Extension by zero on totalizations -/

variable (M) in
open Classical in
/-- Extension by zero of a cochain of the tower over the full subcategory on `S`. -/
noncomputable def extTot (S : Set C.Obj)
    (w : (M.restrict (Subtype.val : S → C.Obj)).tower.Tot) : M.tower.Tot :=
  fun s a => if h : a ∈ S then extIter (M.B a) S s ⟨a, h⟩ (w s ⟨a, h⟩) else 0

theorem extTot_of_mem {S : Set C.Obj} (w : (M.restrict (Subtype.val : S → C.Obj)).tower.Tot)
    (s : ℕ) {a : C.Obj} (h : a ∈ S) :
    M.extTot S w s a = extIter (M.B a) S s ⟨a, h⟩ (w s ⟨a, h⟩) := by
  simp only [extTot, h, ↓reduceDIte]

theorem extTot_of_not_mem {S : Set C.Obj} (w : (M.restrict (Subtype.val : S → C.Obj)).tower.Tot)
    (s : ℕ) {a : C.Obj} (h : a ∉ S) : M.extTot S w s a = 0 := by
  simp only [extTot, h, ↓reduceDIte]

theorem restrictMap_extTot (S : Set C.Obj)
    (w : (M.restrict (Subtype.val : S → C.Obj)).tower.Tot) :
    (M.restrictMap (Subtype.val : S → C.Obj)).tot (M.extTot S w) = w := by
  funext s i
  change resIter (M.B i.val) Subtype.val s i (M.extTot S w s i.val) = w s i
  rw [extTot_of_mem w s i.property]
  exact resIter_extIter s i (w s i)

theorem extTot_mem (S : Set C.Obj) {n : ℤ}
    {w : (M.restrict (Subtype.val : S → C.Obj)).tower.Tot}
    (hw : w ∈ (M.restrict (Subtype.val : S → C.Obj)).tower.totDeg n) :
    M.extTot S w ∈ M.tower.totDeg n := by
  intro s a
  by_cases h : a ∈ S
  · rw [extTot_of_mem w s h]
    exact extIter_deg (M.deg a) S s ⟨a, h⟩ _ _ (hw s ⟨a, h⟩)
  · rw [extTot_of_not_mem w s h]
    exact zero_mem _

/-! ### Partial solutions and Zorn's lemma -/

variable (M) in
/-- A partial solution: a set of objects and a global cochain. -/
structure Part where
  /-- The objects on whose strings the cochain is a solution. -/
  S : Set C.Obj
  /-- The cochain. -/
  ψ : M.tower.Tot

instance : Preorder M.Part where
  le p q := p.S ⊆ q.S ∧ M.Agree p.S p.ψ q.ψ
  le_refl p := ⟨subset_rfl, Agree.refl _⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans (h'.2.mono h.1)⟩

theorem Part.le_def {p q : M.Part} : p ≤ q ↔ p.S ⊆ q.S ∧ M.Agree p.S p.ψ q.ψ := Iff.rfl

/-- A nonempty chain of partial solutions glues to a cochain agreeing with each member on its
set of objects. -/
theorem Part.exists_glue {c : Set M.Part} (hc : IsChain (· ≤ ·) c) {y : M.Part} (hy : y ∈ c) :
    ∃ ψ : M.tower.Tot, (∀ p ∈ c, M.Agree p.S p.ψ ψ) ∧
      ∀ m, (∀ p ∈ c, p.ψ ∈ M.tower.totDeg m) → ψ ∈ M.tower.totDeg m := by
  classical
  let pick : Set C.Obj → M.Part := fun A => if h : ∃ q ∈ c, A ⊆ q.S then h.choose else y
  have hpick : ∀ A, ∀ q ∈ c, A ⊆ q.S → pick A ∈ c ∧ A ⊆ (pick A).S := fun A q hq hA => by
    have h : ∃ q ∈ c, A ⊆ q.S := ⟨q, hq, hA⟩
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec
  have hpick' : ∀ A, pick A ∈ c := fun A => by
    by_cases h : ∃ q ∈ c, A ⊆ q.S
    · simp only [pick, h, ↓reduceDIte]
      exact h.choose_spec.1
    · simp only [pick, h, ↓reduceDIte]
      exact hy
  refine ⟨fun s a => glue pick s a {a} (fun p => p.ψ s a), fun p hp s a ha => ?_,
    fun m hm s a => glue_deg (M.deg a) pick s a _ {a} _ fun A => hm _ (hpick' A) s a⟩
  refine agreeIter_glue Part.S c pick hpick s a {a} (fun p => p.ψ s a)
    (fun q hq r hr hqa hra => ?_) p hp (Set.singleton_subset_iff.mpr ha)
  rcases hc.total hq hr with h | h
  · exact (h.2 s a (hqa rfl)).mono Set.inter_subset_left
  · exact (h.2 s a (hra rfl)).symm.mono Set.inter_subset_right

variable (M) in
/-- The partial solutions of `D ψ = X` in degree `m` on sets of objects containing the
generators. -/
def solSet (ι : I → C.Obj) (m : ℤ) (X : M.tower.Tot) : Set M.Part :=
  {p | Set.range ι ⊆ p.S ∧ p.ψ ∈ M.tower.totDeg m ∧ M.Agree p.S (M.tower.D p.ψ) X}

/-- **Zorn.** If every partial solution extends to one more object, every partial solution
extends to a global solution. -/
theorem exists_solution_of_step {ι : I → C.Obj} {m : ℤ} {X : M.tower.Tot}
    (hstep : ∀ p ∈ M.solSet ι m X, ∀ x, ∃ p' ∈ M.solSet ι m X, p ≤ p' ∧ x ∈ p'.S)
    {p₀ : M.Part} (hp₀ : p₀ ∈ M.solSet ι m X) :
    ∃ ψ ∈ M.tower.totDeg m, M.tower.D ψ = X ∧ M.Agree p₀.S p₀.ψ ψ := by
  obtain ⟨p, hle, hmax⟩ := zorn_le_nonempty₀ (M.solSet ι m X) (fun c hcs hc y hy => by
    obtain ⟨ψ, hψ, hdeg⟩ := Part.exists_glue hc hy
    have hdir : DirectedOn (· ⊆ ·) (Part.S '' c) :=
      (hc.image_of_map_rel _ _ Part.S fun _ _ h => h.1).directedOn
    refine ⟨⟨⋃₀ (Part.S '' c), ψ⟩, ⟨((hcs hy).1.trans (Set.subset_sUnion_of_mem ⟨y, hy, rfl⟩)),
      hdeg m fun p hp => (hcs hp).2.1, ?_⟩, fun z hz =>
        ⟨Set.subset_sUnion_of_mem ⟨z, hz, rfl⟩, hψ z hz⟩⟩
    refine agree_sUnion (⟨y.S, y, hy, rfl⟩ : (Part.S '' c).Nonempty) hdir ?_
    rintro T ⟨q, hq, rfl⟩
    exact (hψ q hq).symm.D.trans (hcs hq).2.2) p₀ hp₀
  have huniv : ∀ x, x ∈ p.S := fun x => by
    obtain ⟨p', hp', hpp', hx⟩ := hstep p hmax.1 x
    exact (hmax.2 hp' hpp').1 hx
  refine ⟨p.ψ, hmax.1.2.1, ?_, hle.2⟩
  exact (hmax.1.2.2.mono fun x _ => huniv x).eq_of_univ

/-! ### The one-object step -/

/-- Adding one object `x` to a set of objects containing the generators does not change
cohomology, if adding `x` to any family containing the generators does not. -/
theorem resBij_insert (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj}
    {x : C.Obj} (hx : M.AddInv ι x) {S : Set C.Obj} (hS : Set.range ι ⊆ S) :
    M.ResBij (Subtype.val : ↥(insert x S) → C.Obj) (Set.inclusion (Set.subset_insert x S)) := by
  let e : Option S → ↥(insert x S) := fun o =>
    o.elim ⟨x, Set.mem_insert _ _⟩ (Set.inclusion (Set.subset_insert x S))
  have he : Function.Surjective e := by
    rintro ⟨b, hb | hb⟩
    · subst hb
      exact ⟨none, rfl⟩
    · exact ⟨some ⟨b, hb⟩, rfl⟩
  have h1 : M.ResBij (Subtype.val : ↥(insert x S) → C.Obj) e := resBij_of_surjective hu hone _ he
  have h2 : M.ResBij (Subtype.val ∘ e) some :=
    (hx S Subtype.val fun i => ⟨⟨ι i, hS ⟨i, rfl⟩⟩, rfl⟩).congr fun o => by cases o <;> rfl
  exact h1.trans h2 fun _ => rfl

theorem agree_iff_insert (x : C.Obj) (S : Set C.Obj) (φ ψ : M.tower.Tot) :
    M.Agree S φ ψ ↔
      ((M.restrict (Subtype.val : ↥(insert x S) → C.Obj)).restrictMap
          (Set.inclusion (Set.subset_insert x S))).tot
        ((M.restrictMap (Subtype.val : ↥(insert x S) → C.Obj)).tot φ) =
      ((M.restrict (Subtype.val : ↥(insert x S) → C.Obj)).restrictMap
          (Set.inclusion (Set.subset_insert x S))).tot
        ((M.restrictMap (Subtype.val : ↥(insert x S) → C.Obj)).tot ψ) := by
  rw [M.restrictMap_comp_tot, M.restrictMap_comp_tot]
  exact M.agree_iff S φ ψ

theorem restrictMap_insert_extTot (x : C.Obj) (S : Set C.Obj)
    (w : (M.restrict (Subtype.val : S → C.Obj)).tower.Tot) :
    ((M.restrict (Subtype.val : ↥(insert x S) → C.Obj)).restrictMap
        (Set.inclusion (Set.subset_insert x S))).tot
      ((M.restrictMap (Subtype.val : ↥(insert x S) → C.Obj)).tot (M.extTot S w)) = w := by
  rw [M.restrictMap_comp_tot]
  exact restrictMap_extTot S w

/-- One step for cocycles: a partial cocycle extends to one more object. -/
theorem solSet_step_cocycle (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (hadd : ∀ x, M.AddInv ι x) {n : ℤ} :
    ∀ p ∈ M.solSet ι n 0, ∀ x, ∃ p' ∈ M.solSet ι n 0, p ≤ p' ∧ x ∈ p'.S := by
  rintro ⟨S, ψ⟩ ⟨hS, hψ, hD⟩ x
  have hb := resBij_insert hu hone (hadd x) hS
  have hD' := (agree_iff_insert x S _ _).mp hD
  rw [map_zero, map_zero, Tower.Map.tot_D, Tower.Map.tot_D] at hD'
  obtain ⟨ψ', hψ', hD'', he⟩ := Tower.Map.lift_cocycle_step _ _ (hb n).2 (M.extTot _)
    (restrictMap_extTot _) (fun _ _ => extTot_mem _) (M.extTot S) (restrictMap_insert_extTot x S)
    (fun _ _ => extTot_mem _) hψ hD'
  refine ⟨⟨insert x S, ψ'⟩, ⟨hS.trans (Set.subset_insert _ _), hψ', ?_⟩,
    ⟨Set.subset_insert _ _, (agree_iff_insert x S _ _).mpr he.symm⟩, Set.mem_insert _ _⟩
  rw [agree_iff, Tower.Map.tot_D, hD'', map_zero]

/-- One step for primitives: a partial primitive of a cocycle extends to one more object. -/
theorem solSet_step_primitive (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (hadd : ∀ x, M.AddInv ι x) {n : ℤ} {φ : M.tower.Tot}
    (hφ : φ ∈ M.tower.totDeg n) (hDφ : M.tower.D φ = 0) :
    ∀ p ∈ M.solSet ι (n - 1) φ, ∀ x, ∃ p' ∈ M.solSet ι (n - 1) φ, p ≤ p' ∧ x ∈ p'.S := by
  rintro ⟨S, γ⟩ ⟨hS, hγ, hD⟩ x
  have hb := resBij_insert hu hone (hadd x) hS
  obtain ⟨γ', hγ', hD', he⟩ := Tower.Map.lift_primitive_step _ _ (hb n).1 (hb (n - 1)).2
    (M.extTot _) (restrictMap_extTot _) (fun _ _ => extTot_mem _) (M.extTot S)
    (restrictMap_insert_extTot x S) (fun _ _ => extTot_mem _) hφ hDφ hγ
    ((agree_iff_insert x S _ _).mp hD)
  exact ⟨⟨insert x S, γ'⟩, ⟨hS.trans (Set.subset_insert _ _), hγ', (agree_iff _ _ _ _).mpr hD'⟩,
    ⟨Set.subset_insert _ _, (agree_iff_insert x S _ _).mpr he.symm⟩, Set.mem_insert _ _⟩

/-! ### Morita invariance without finiteness -/

/-- **Restriction to the set of generators**: if adding any object to any family containing the
generators does not change cohomology, restriction from `C` to the full subcategory on the set
of generators is bijective on cohomology of the tower, in every degree. -/
theorem restrictMap_cohomology_bijective_range (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} (hadd : ∀ x, M.AddInv ι x) (n : ℤ) :
    Function.Bijective
      ((M.restrictMap (Subtype.val : Set.range ι → C.Obj)).cohomology n) := by
  refine ⟨Tower.Map.cohomology_injective _ n fun φ hφ hDφ ψ hψ he => ?_,
    Tower.Map.cohomology_surjective _ n fun z hz hDz => ?_⟩
  · have hp₀ : (⟨Set.range ι, M.extTot _ ψ⟩ : M.Part) ∈ M.solSet ι (n - 1) φ := by
      refine ⟨subset_rfl, extTot_mem _ hψ, (agree_iff _ _ _ _).mpr ?_⟩
      rw [Tower.Map.tot_D, restrictMap_extTot, he]
    obtain ⟨χ, hχ, hDχ, -⟩ :=
      exists_solution_of_step (solSet_step_primitive hu hone hadd hφ hDφ) hp₀
    exact ⟨χ, hχ, hDχ⟩
  · have hp₀ : (⟨Set.range ι, M.extTot _ z⟩ : M.Part) ∈ M.solSet ι n 0 := by
      refine ⟨subset_rfl, extTot_mem _ hz, (agree_iff _ _ _ _).mpr ?_⟩
      rw [Tower.Map.tot_D, restrictMap_extTot, hDz, map_zero]
    obtain ⟨ψ, hψ, hDψ, hag⟩ := exists_solution_of_step (solSet_step_cocycle hu hone hadd) hp₀
    refine ⟨ψ, hψ, hDψ, 0, zero_mem _, ?_⟩
    rw [map_zero, add_zero, ← (agree_iff _ _ _ _).mp hag, restrictMap_extTot]

/-- **Morita invariance, given the one-object step**, in every degree: if adding any object of
`C` to any family containing the generators `ι` does not change cohomology, restriction to the
full subcategory on `ι` is bijective on cohomology of the transformation tower. No finiteness
is assumed. -/
theorem restrictMap_cohomology_bijective_of_addInv (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} (hadd : ∀ x, M.AddInv ι x) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) := by
  have h1 : M.ResBij (Subtype.val : Set.range ι → C.Obj) (Set.rangeFactorization ι) :=
    resBij_of_surjective hu hone _ Set.rangeFactorization_surjective
  have h := (h1 n).comp (restrictMap_cohomology_bijective_range hu hone hadd n)
  rw [M.restrictMap_comp_cohomology] at h
  exact h

/-- **Morita invariance for perfect hulls**, in every degree, without finiteness: for a unital
dg bimodule with identities of degree `0`, if every object of `C` is in the perfect hull of the
generators `ι` (`DGLinCat.InHull`), restriction to the full subcategory on `ι` is bijective on
cohomology of the transformation tower. -/
theorem restrictMap_cohomology_bijective_inHull (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} (h : ∀ a, InHull u ι a) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) :=
  restrictMap_cohomology_bijective_of_addInv hu hone
    (fun x => addInv_of_inHull hu hone (coneStep hu hone) (oddRetractStep hu hone) (h x)) n

end DGCoeff

end ExoticS4.Strict

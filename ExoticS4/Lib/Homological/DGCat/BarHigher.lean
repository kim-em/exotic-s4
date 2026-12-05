module

public import ExoticS4.Lib.Homological.DGCat.BarMapCoherent

/-!
# Higher endpoint operations on many-object bar tensors

Route S option (c), F l.1372–1383, 2729–2756.
An operation of arity `n` consumes a suffix of `n` shifted arrows and its module
input. Its extension retains the exterior arrows by tensoring with their identities.
These are actual multilinear tensor operations, not arbitrary bar matrix entries.
The degree-zero condition is imposed after the bar shifts. Quotienting identity
slots below constructs linear modules and maps; no normalized differential or
geometric kernel is constructed. The geometric operations and their compatibility
with the differential remain additional obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.DGCat.BarHigher

open CoherentBar

variable {k : Type} [CommRing k] {C : DGCat k}
  {L L' L'' L''' : C.LeftModule}

/-- Higher endpoint components, curried through the actual bar tensor modules.
No bound on the arity is required: only finitely many apply to a fixed input. -/
abbrev Operations (L L' : C.LeftModule) :=
  ∀ n c, (barT L n c).V →ₗ[k] (L'.obj c).V

/-- Extend a suffix operation, retaining `m` exterior shifted arrows. -/
noncomputable def entry (f : Operations L L') :
    ∀ n m c, (barT L n c).V →ₗ[k] (barT L' m c).V
  | n, 0, c => f n c
  | n, m + 1, c => match n with
    | 0 => 0
    | n + 1 => mapStep false (entry f n m) c

@[simp] theorem entry_zero (f : Operations L L') (n : ℕ) (c : C.Obj) :
    entry f n 0 c = f n c :=
  match n with
  | 0 => rfl
  | _ + 1 => rfl

@[simp] theorem entry_succ (f : Operations L L') (n m : ℕ) (c : C.Obj) :
    entry f (n + 1) (m + 1) c = mapStep false (entry f n m) c := rfl

@[simp] theorem entry_first_zero (f : Operations L L') (m : ℕ) (c : C.Obj) :
    entry f 0 (m + 1) c = 0 := rfl

theorem entry_above (f : Operations L L') : ∀ n m, n < m → ∀ c,
    entry f n m c = 0
  | n, 0, h, _ => (Nat.not_lt_zero n h).elim
  | 0, _m + 1, _, _ => rfl
  | n + 1, m + 1, h, c => LinearMap.ext fun x =>
      (mapStep_congr false
        (fun c t => LinearMap.congr_fun (entry_above f n m (Nat.lt_of_succ_lt_succ h) c) t)
        c x).trans (mapStep_zero false c x)

/-- The operation representing the identity: no positive-arity component. -/
noncomputable def unit (L : C.LeftModule) : Operations L L
  | 0, _ => LinearMap.id
  | _ + 1, _ => 0

/-- Substitute `f` into `g`, summing over every possible retained prefix. -/
noncomputable def subst (g : Operations L' L'') (f : Operations L L') : Operations L L'' :=
  fun n c => ∑ m ∈ Finset.range (n + 1), g m c ∘ₗ entry f n m c

/-- Realization on the direct sum of all bar lengths at an exterior object. -/
noncomputable def realize (f : Operations L L') (c : C.Obj) :
    Chains (fun n => barT L n c) →ₗ[k] Chains (fun n => barT L' n c) :=
  extend (assemble (fun n m => entry f n m c))

/-- Realization recovers every higher component by projecting to length zero. -/
theorem realize_component (f : Operations L L') (n m : ℕ) (c : C.Obj) (x : (barT L n c).V) :
    proj (fun n => barT L' n c) m (realize f c (incl (fun n => barT L n c) n x)) =
      entry f n m c x :=
  (congrArg (proj (fun n => barT L' n c) m)
    (extend_incl (assemble (fun n m => entry f n m c)) n x)).trans
    (assemble_proj (fun n m => entry f n m c) (fun n m h => entry_above f n m h c) n m x)

/-- Realization preserves the finite length filtration. -/
theorem realize_preserves (f : Operations L L') (c : C.Obj) (n : ℕ)
    {x : Chains (fun n => barT L n c)} (hx : x ∈ length (fun n => barT L n c) n) :
    realize f c x ∈ length (fun n => barT L' n c) n :=
  extend_preserves (assemble (fun n m => entry f n m c))
    (assemble_lower (fun n m => entry f n m c)) n hx

/-- Distinct higher components cannot have the same direct-sum realization. -/
theorem realize_injective {f g : Operations L L'}
    (h : ∀ c, realize f c = realize g c) : f = g :=
  funext fun n => funext fun c => LinearMap.ext fun x =>
    (LinearMap.congr_fun (entry_zero f n c) x).symm.trans
      ((realize_component f n 0 c x).symm.trans
        ((congrArg (fun r => proj (fun n => barT L' n c) 0
          (r (incl (fun n => barT L n c) n x))) (h c)).trans
          ((realize_component g n 0 c x).trans (LinearMap.congr_fun (entry_zero g n c) x))))

/-- Retained exterior arrows are unchanged, including their object labels. -/
theorem entry_gen (f : Operations L L') (n m : ℕ) (c c' : C.Obj)
    (a : (C.Hom c' c).V) (x : (barT L n c').V) :
    entry f (n + 1) (m + 1) c (barGen C (barT L n) c c' a x) =
      barGen C (barT L' m) c c' a (entry f n m c' x) :=
  mapStep_gen false (entry f n m) c c' a x

/-- Higher substitution is respected by every retained exterior length. -/
theorem entry_subst (g : Operations L' L'') (f : Operations L L') :
    ∀ n t c, entry (subst g f) n t c =
      ∑ m ∈ Finset.range (n + 1), entry g m t c ∘ₗ entry f n m c
  | n, 0, c => by simp only [entry_zero, subst]
  | 0, t + 1, c => by
      simp only [entry_first_zero, Nat.zero_add, Finset.sum_range_one, LinearMap.zero_comp]
  | n + 1, t + 1, c => by
      simpa only [entry_succ, Finset.sum_range_succ', entry_first_zero,
        LinearMap.zero_comp, add_zero] using
        (barStep_ext (fun c' a x => by
          simp only [mapStep_gen, spar_false, LinearMap.sum_apply, LinearMap.comp_apply,
            entry_subst g f n t c', map_sum]) :
          mapStep false (entry (subst g f) n t) c =
            ∑ m ∈ Finset.range (n + 1),
              mapStep false (entry g m t) c ∘ₗ mapStep false (entry f n m) c)

/-- Projection of a realized operation on any bounded-length chain. -/
theorem proj_realize_bounded (f : Operations L L') (c : C.Obj) (n t : ℕ)
    {x : Chains (fun n => barT L n c)} (hx : x ∈ length (fun n => barT L n c) n) :
    proj (fun n => barT L' n c) t (realize f c x) =
      ∑ m ∈ Finset.range (n + 1), entry f m t c (proj (fun n => barT L n c) m x) := by
  simpa only [realize, map_sum, assemble_proj (fun n m => entry f n m c)
    (fun n m h => entry_above f n m h c)] using
    congrArg (proj (fun n => barT L' n c) t)
      (extend_on_length (assemble (fun n m => entry f n m c)) n hx)

/-- Substituting actual higher operations realizes as composition of linear maps. -/
theorem realize_subst (g : Operations L' L'') (f : Operations L L') (c : C.Obj) :
    realize (subst g f) c = realize g c ∘ₗ realize f c :=
  DirectSum.linearMap_ext k (M := fun n => (barT L n c).V)
    (fun n => LinearMap.ext fun x => DirectSum.ext_component k (fun t =>
      (realize_component (subst g f) n t c x).trans
        ((LinearMap.congr_fun (entry_subst g f n t c) x).trans (by
          change (∑ m ∈ Finset.range (n + 1), entry g m t c ∘ₗ entry f n m c) x =
            proj (fun n => barT L'' n c) t
              (realize g c (realize f c (incl (fun n => barT L n c) n x)))
          simpa only [LinearMap.sum_apply, LinearMap.comp_apply, realize_component] using
            (proj_realize_bounded g c n t
              (realize_preserves f c n (incl_mem_length (fun n => barT L n c) le_rfl x))).symm))))

/-- The identity extension has no strictly length-lowering entry. -/
theorem entry_unit_below : ∀ n m, m < n → ∀ c,
    entry (unit L) n m c = 0
  | 0, m, h, _ => (Nat.not_lt_zero m h).elim
  | _n + 1, 0, _, _ => rfl
  | n + 1, m + 1, h, c => LinearMap.ext fun x =>
      (mapStep_congr false
        (fun c t => LinearMap.congr_fun (entry_unit_below n m (Nat.lt_of_succ_lt_succ h) c) t)
        c x).trans (mapStep_zero false c x)

/-- Every diagonal entry of the identity operation is the actual tensor identity. -/
theorem entry_unit_self : ∀ n c,
    entry (unit L) n n c = LinearMap.id
  | 0, _ => rfl
  | n + 1, c => LinearMap.ext fun x =>
      (mapStep_congr false
        (fun c t => LinearMap.congr_fun (entry_unit_self n c) t) c x).trans
        (mapStep_id c x)

theorem entry_unit_ne (n m : ℕ) (h : n ≠ m) (c : C.Obj) :
    entry (unit L) n m c = 0 :=
  (lt_or_gt_of_ne h).elim
    (fun h => entry_above (unit L) n m h c) (fun h => entry_unit_below n m h c)

/-- The higher unit realizes as the identity on all finite bar chains. -/
theorem realize_unit (L : C.LeftModule) (c : C.Obj) :
    realize (unit L) c = LinearMap.id :=
  DirectSum.linearMap_ext k (M := fun n => (barT L n c).V)
    (fun n => LinearMap.ext fun x =>
      (extend_incl (assemble (fun n m => entry (unit L) n m c)) n x).trans (by
        change assemble (fun n m => entry (unit L) n m c) n x =
          incl (fun n => barT L n c) n x
        simpa only [assemble, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
          (Finset.sum_eq_single (s := Finset.range (n + 1))
            (f := fun m => incl (fun n => barT L n c) m (entry (unit L) n m c x)) n
            (fun m _ hmn => by
              simp only [entry_unit_ne n m hmn.symm c, LinearMap.zero_apply, map_zero])
            (fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim)).trans
              (congrArg (incl (fun n => barT L n c) n)
                (LinearMap.congr_fun (entry_unit_self n c) x))))

/-- Substitution is associative in every arity, with all exterior objects retained. -/
theorem subst_assoc (h : Operations L'' L''') (g : Operations L' L'') (f : Operations L L') :
    subst h (subst g f) = subst (subst h g) f :=
  realize_injective fun c => by simp only [realize_subst, LinearMap.comp_assoc]

/-- The higher unit is a left unit for substitution. -/
theorem unit_subst (f : Operations L L') : subst (unit L') f = f :=
  realize_injective fun c => by simp only [realize_subst, realize_unit, LinearMap.id_comp]

/-- The higher unit is a right unit for substitution. -/
theorem subst_unit (f : Operations L L') : subst f (unit L) = f :=
  realize_injective fun c => by simp only [realize_subst, realize_unit, LinearMap.comp_id]

/-- Tensor generators with an identity arrow in some bar slot. Arbitrary suffix
tensors and all exterior objects are retained. Their linear span is the usual
normalization submodule; scalar multiples of identities are included by linearity. -/
inductive Degenerate (L : C.LeftModule) : ∀ n c, (barT L n c).V → Prop where
  | head (n : ℕ) (c : C.Obj) (x : (barT L n c).V) :
      Degenerate L (n + 1) c (barGen C (barT L n) c c (C.id c) x)
  | tail (n : ℕ) (c c' : C.Obj) (a : (C.Hom c' c).V) (x : (barT L n c').V)
      (hx : Degenerate L n c' x) :
      Degenerate L (n + 1) c (barGen C (barT L n) c c' a x)

/-- A normalized higher endpoint operation kills an identity in any consumed slot. -/
def Normalized (f : Operations L L') : Prop :=
  ∀ n c x, Degenerate L n c x → f n c x = 0

/-- The higher identity is normalized. -/
theorem unit_normalized (L : C.LeftModule) : Normalized (unit L) :=
  fun _ _ _ hx => by cases hx <;> rfl

/-- An identity slot is either consumed (giving zero) or retained as a genuine
identity slot. This is the normalization argument for higher substitution. -/
theorem entry_degenerate (f : Operations L L') (hf : Normalized f) :
    ∀ {n c x}, Degenerate L n c x → ∀ m,
      entry f n m c x = 0 ∨ Degenerate L' m c (entry f n m c x)
  | n, c, x, hx, 0 => Or.inl ((LinearMap.congr_fun (entry_zero f n c) x).trans (hf n c x hx))
  | _, _, _, .head n c x, m + 1 => Or.inr
      ((entry_gen f n m c c (C.id c) x).symm ▸ Degenerate.head m c (entry f n m c x))
  | _, _, _, .tail n c c' a x hx, m + 1 =>
      (entry_degenerate f hf hx m).elim
        (fun h => Or.inl ((entry_gen f n m c c' a x).trans
          ((congrArg (barGen C (barT L' m) c c' a) h).trans
            (map_zero (barGen C (barT L' m) c c' a)))))
        (fun h => Or.inr ((entry_gen f n m c c' a x).symm ▸
          Degenerate.tail m c c' a (entry f n m c' x) h))

/-- Normalized higher operations are closed under all-arity substitution. -/
theorem normalized_subst (g : Operations L' L'') (f : Operations L L')
    (hg : Normalized g) (hf : Normalized f) : Normalized (subst g f) :=
  fun n c x hx => by
    simpa only [subst, LinearMap.sum_apply, LinearMap.comp_apply] using
      (Finset.sum_eq_zero (s := Finset.range (n + 1))
        (f := fun m => g m c (entry f n m c x)) (fun m _ =>
          (entry_degenerate f hf hx m).elim
            (fun h => (congrArg (g m c) h).trans (map_zero (g m c)))
            (fun h => hg m c _ h)))

/-- The normalization submodule on the direct-sum bar chains at an exterior object. -/
noncomputable def degenerates (L : C.LeftModule) (c : C.Obj) :
    Submodule k (Chains (fun n => barT L n c)) :=
  Submodule.span k {y | ∃ n x, Degenerate L n c x ∧ incl (fun n => barT L n c) n x = y}

theorem incl_mem_degenerates {n : ℕ} {c : C.Obj} {x : (barT L n c).V}
    (hx : Degenerate L n c x) : incl (fun n => barT L n c) n x ∈ degenerates L c :=
  Submodule.subset_span ⟨n, x, hx, rfl⟩

/-- Normalized higher operations preserve the entire normalization submodule. -/
theorem realize_degenerates (f : Operations L L') (hf : Normalized f) (c : C.Obj) :
    degenerates L c ≤ (degenerates L' c).comap (realize f c) :=
  Submodule.span_le.mpr fun _ ⟨n, x, hx, hy⟩ => hy ▸ (show
    realize f c (incl (fun n => barT L n c) n x) ∈ degenerates L' c from by
      simpa only [realize, extend_incl, assemble, LinearMap.sum_apply, LinearMap.comp_apply] using
        ((degenerates L' c).sum_mem (t := Finset.range (n + 1)) (fun m _ =>
          (entry_degenerate f hf hx m).elim
            (fun h => ((congrArg (incl (fun n => barT L' n c) m) h).trans
              (map_zero (incl (fun n => barT L' n c) m))).symm ▸ zero_mem _)
            (fun h => incl_mem_degenerates h))))

/-- The actual map on reduced chains, obtained by quotienting identity slots. -/
noncomputable def normalizedRealize (f : Operations L L') (hf : Normalized f) (c : C.Obj) :
    (Chains (fun n => barT L n c) ⧸ degenerates L c) →ₗ[k]
      (Chains (fun n => barT L' n c) ⧸ degenerates L' c) :=
  (degenerates L c).mapQ (degenerates L' c) (realize f c) (realize_degenerates f hf c)

/-- Substitution descends to composition on the reduced chains. -/
theorem normalizedRealize_subst (g : Operations L' L'') (f : Operations L L')
    (hg : Normalized g) (hf : Normalized f) (c : C.Obj) :
    normalizedRealize (subst g f) (normalized_subst g f hg hf) c =
      normalizedRealize g hg c ∘ₗ normalizedRealize f hf c := by
  simpa only [normalizedRealize, realize_subst] using
    (degenerates L c).mapQ_comp (degenerates L' c) (degenerates L'' c)
      (realize f c) (realize g c) (realize_degenerates f hf c) (realize_degenerates g hg c)

/-- The higher unit descends to the identity on reduced chains. -/
theorem normalizedRealize_unit (L : C.LeftModule) (c : C.Obj) :
    normalizedRealize (unit L) (unit_normalized L) c = LinearMap.id := by
  simp only [normalizedRealize, realize_unit, Submodule.mapQ_id]

/-- The degree condition needed to use higher operations as coherent bar maps.
The shifts are already included in the source, so this is total bidegree `(0,0)`. -/
def DegreeZero (f : Operations L L') : Prop :=
  ∀ n c h q x, x ∈ (barT L n c).deg h q → f n c x ∈ (L'.obj c).deg h q

/-- Tensor extension of a degree-zero higher operation preserves total bidegree. -/
theorem entry_degree (f : Operations L L') (hf : DegreeZero f) :
    ∀ n m c h q x, x ∈ (barT L n c).deg h q → entry f n m c x ∈ (barT L' m c).deg h q
  | n, 0, c, h, q, x, hx => (LinearMap.congr_fun (entry_zero f n c) x).symm ▸ hf n c h q x hx
  | 0, _m + 1, _, _, _, _, _ => zero_mem _
  | n + 1, m + 1, c, h, q, x, hx => by
      change mapStep false (entry f n m) c x ∈ (barStep C (barT L' m) c).deg h q
      simpa only [add_zero] using
        (mapStep_deg false 0 (entry f n m)
          (fun c h q x hx => by simpa only [add_zero] using entry_degree f hf n m c h q x hx)
          c h q x hx)

/-- The higher unit has total bidegree `(0,0)`. -/
theorem unit_degree (L : C.LeftModule) : DegreeZero (unit L)
  | 0, _, _, _, _, hx => hx
  | _n + 1, _, _, _, _, _ => zero_mem _

/-- Substitution preserves the total degree-zero condition. -/
theorem degree_subst (g : Operations L' L'') (f : Operations L L')
    (hg : DegreeZero g) (hf : DegreeZero f) : DegreeZero (subst g f) :=
  fun n c h q x hx => by
    simpa only [subst, LinearMap.sum_apply, LinearMap.comp_apply] using
      (((L''.obj c).deg h q).sum_mem (t := Finset.range (n + 1))
        (fun m _ => hg m c h q _ (entry_degree f hf n m c h q x hx)))

/-- Realize higher tensor operations as a coherent map, from their actual finite
differential equations. This does not assume the resulting chain map as input. -/
noncomputable def coherentMap (f : Operations L L') (hf : DegreeZero f) (c : C.Obj)
    (S : Data (fun n => barT L n c)) (T : Data (fun n => barT L' n c))
    (hchain : ∀ n t x,
      (∑ m ∈ Finset.range (n + 1), T.entry m t (entry f n m c x)) =
        ∑ m ∈ Finset.range (n + 1), entry f m t c (S.entry n m x)) : Map S T :=
  Map.ofComponents (fun n m => entry f n m c) (fun n m h => entry_above f n m h c)
    (fun n m h q x hx => entry_degree f hf n m c h q x hx) hchain

/-- The coherent-map realization is the canonical extension of the tensor operations. -/
theorem coherentMap_f (f : Operations L L') (hf : DegreeZero f) (c : C.Obj)
    (S : Data (fun n => barT L n c)) (T : Data (fun n => barT L' n c))
    (hchain : ∀ n t x,
      (∑ m ∈ Finset.range (n + 1), T.entry m t (entry f n m c x)) =
        ∑ m ∈ Finset.range (n + 1), entry f m t c (S.entry n m x)) :
    (coherentMap f hf c S T hchain).chainMap.f = realize f c := rfl

/-- Once the differential equations are proved for two operations, coherent-map
composition realizes their higher substitution without any further chain equations. -/
theorem comp_realizes_subst (g : Operations L' L'') (f : Operations L L') (c : C.Obj)
    {S : Data (fun n => barT L n c)} {T : Data (fun n => barT L' n c)}
    {U : Data (fun n => barT L'' n c)} (F : Map S T) (G : Map T U)
    (hF : F.chainMap.f = realize f c) (hG : G.chainMap.f = realize g c) :
    (G.comp F).chainMap.f = realize (subst g f) c :=
  (Map.ofHom_chainMap_f (G.chainMap.comp F.chainMap)
    (fun n _ hx => G.preserves_length n (F.preserves_length n hx))).trans
      ((congrArg₂ (fun a b => a ∘ₗ b) hG hF).trans (realize_subst g f c).symm)

/-- The coherent identity realizes the higher unit on every layer. -/
theorem id_realizes_unit (L : C.LeftModule) (c : C.Obj)
    (S : Data (fun n => barT L n c)) :
    (Map.id S).chainMap.f = realize (unit L) c :=
  (Map.ofHom_chainMap_f (GComplex.Hom.id S.complex) (fun _ _ hx => hx)).trans
    (realize_unit L c).symm

end ExoticS4.DGCat.BarHigher

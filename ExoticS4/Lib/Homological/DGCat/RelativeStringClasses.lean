module

public import ExoticS4.Lib.Homological.DGCat.RelativeTermCohomology
public import ExoticS4.Lib.Homological.DGCat.InducedCone
public import ExoticS4.Lib.Strict.BarEndpoint

/-!
# Fixed-string classes in the derived relative terms

F 3022–3033 uses a disjoint union of one-object symbol categories. Its
off-diagonal chain groups vanish. Projection at a vertex is consequently
a module map. Apply such projections at the successive derived balances
in the normalized terms of #806, retaining all lengths of the inner bars.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open DirectSum Filter TensorProduct GComplex

variable {k : Type} [Field k] {C D : DGCat k}

open Classical in
private theorem eventually_sum_id {ι I : Type} {l : Filter I} {V : ι → Type}
    [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] (f : I → ∀ j, V j →ₗ[k] V j)
    (h : ∀ j x, ∀ᶠ i in l, f i j x = x) (x : ⨁ j, V j) :
    ∀ᶠ i in l, DirectSum.lmap (f i) x = x :=
  DirectSum.induction_on x (Eventually.of_forall fun _ => map_zero _)
    (fun j y => (h j y).mono fun i hi => (DirectSum.lmap_lof (f i) j y).trans (congrArg _ hi))
    (fun x y hx hy => (hx.and hy).mono fun _ hi =>
      (map_add _ x y).trans (congrArg₂ (· + ·) hi.1 hi.2))

private theorem eventually_tensor_id {I V U : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] {l : Filter I} (f : I → V →ₗ[k] V)
    (h : ∀ x, ∀ᶠ i in l, f i x = x) (z : U ⊗[k] V) :
    ∀ᶠ i in l, TensorProduct.map (LinearMap.id : U →ₗ[k] U) (f i) z = z :=
  TensorProduct.inductionOn z
    (fun u v => (h v).mono fun _ hi =>
      (TensorProduct.map_tmul _ _ u v).trans (congrArg (u ⊗ₜ ·) hi))
    (fun x y hx hy => (hx.and hy).mono fun _ hi =>
      (map_add _ x y).trans (congrArg₂ (· + ·) hi.1 hi.2))

/-- Finite bar words preserve pointwise eventual equality to the identity
of endpoint actions (F 3039–3044). No uniform bound on objects is needed. -/
theorem barMapV_eventually_id {I : Type} {l : Filter I} (M : C.RightModule) (L : C.LeftModule)
    (f : I → ∀ a, (L.obj a).V →ₗ[k] (L.obj a).V)
    (h : ∀ a x, ∀ᶠ i in l, f i a x = x) (z : (barTensor M L).V) :
    ∀ᶠ i in l, barMapV false M (f i) z = z :=
  have tail : ∀ n a (x : (barT L n a).V), ∀ᶠ i in l, mapT false (f i) n a x = x :=
    Nat.rec (fun a x => h a x) (fun _ ih a x => eventually_sum_id (k := k) _ (fun b =>
      eventually_tensor_id (U := (C.Hom b a).V) _ (ih b)) x)
  eventually_sum_id (k := k) _ (fun n =>
    eventually_sum_id (k := k) _ (fun a => eventually_tensor_id (U := (M.obj a).V) _ (tail n a))) z

namespace RelativeString

/-- The symbol category has no arrows between different objects (F 3022–3023).
Each individual endomorphism algebra can have arbitrary graded pieces. -/
def DisjointVertices (C : DGCat k) : Prop :=
  ∀ a b : C.Obj, a ≠ b → ∀ f : (C.Hom a b).V, f = 0

private def zeroEnd (A : GComplex k) : GComplex.Hom A A :=
  ⟨0, by simp, fun _ _ _ _ => zero_mem _⟩

open Classical in
private def atVertex {L : C.LeftModule} (hC : DisjointVertices C) (v : C.Obj)
    (f : L.Hom L) : L.Hom L where
  app a := if a = v then f.app a else zeroEnd _
  natural a b g x := by
    change (if b = v then f.app b else zeroEnd _).f (L.actL a b g x) =
      L.actL a b g ((if a = v then f.app a else zeroEnd _).f x)
    by_cases he : a = b
    · subst b
      exact if ha : a = v then by
        simpa only [ite_eq_left ha] using (show (f.app a).f (L.actL a a g x) =
          L.actL a a g ((f.app a).f x) from f.natural a a g x)
        else by simp [ha, zeroEnd]
    · by_cases hb : b = v <;> simp [hC a b he g, hb, zeroEnd]

open Classical in
private theorem atVertex_apply {L : C.LeftModule} (hC : DisjointVertices C) (v : C.Obj)
    (f : L.Hom L) (a : C.Obj) (x : (L.obj a).V) :
    ((atVertex hC v f).app a).f x = if a = v then (f.app a).f x else 0 := by
  split <;> simp_all [atVertex, zeroEnd]

/-- Object strings indexed recursively from the exterior right cap to the
exterior left cap. A term with zero relative cofiber letters has one vertex. -/
def Vertices (α : Type) : ℕ → Type
  | 0 => α
  | i + 1 => α × Vertices α i

/-- Number the vertices of a fixed string as in F 3027–3029. -/
def tupleEquiv {α : Type} : ∀ i, Vertices α i ≃ (Fin (i + 1) → α)
  | 0 => (Equiv.funUnique (Fin 1) α).symm
  | i + 1 => (Equiv.prodCongr (Equiv.refl α) (tupleEquiv i)).trans
      (Fin.consEquiv (fun _ : Fin (i + 1 + 1) => α))

/-- The left cap sits at the last vertex of the ordered string. -/
def last {α : Type} : ∀ {i}, Vertices α i → α
  | 0, a => a
  | _ + 1, (_, s) => last s

theorem tupleEquiv_last {α : Type} : ∀ {i} (s : Vertices α i),
    tupleEquiv i s (Fin.last i) = last s
  | 0, _ => rfl
  | i + 1, (v, s) => (Fin.cons_succ (α := fun _ => α) v (tupleEquiv i s) (Fin.last i)).trans
      (tupleEquiv_last s)

variable (F : DGFunctor C D) (L : D.LeftModule) (hC : DisjointVertices C)

/-- The fixed-string operator on the relative left module. Each recursive
step applies the inner operator through the full derived cofiber balance. -/
@[no_expose] def operator : ∀ i, Vertices C.Obj i →
    (F.relativeLeftTerm L i).Hom (F.relativeLeftTerm L i)
  | 0, a => atVertex hC a ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
  | i + 1, (a, s) => atVertex hC a (F.relativeCofiber.mapTensorLeft (operator i s))

open Classical in
private def grid {α : Type} (U : Finset α) : ∀ i, Finset (Vertices α i)
  | 0 => U
  | i + 1 => U ×ˢ grid U i

private theorem bar_sum (M : C.RightModule) (X : C.LeftModule) {ι : Type} (t : Finset ι)
    (u : ι → X.Hom X) (x : (barTensor M X).V) :
    (∑ j ∈ t, (barMap M (u j)).f x) =
      barMapV false M (fun a => ∑ j ∈ t, ((u j).app a).f) x :=
  let g : ι → ∀ a, (X.obj a).V →ₗ[k] (X.obj a).V := fun j a => ((u j).app a).f
  have e := LinearMap.congr_fun (map_sum (BarEndpoint.barMapLinear false M X X) g t) x
  have pointwise : (∑ j ∈ t, g j) = fun a => ∑ j ∈ t, ((u j).app a).f :=
    funext fun a => Finset.sum_apply a t g
  by simpa only [pointwise, LinearMap.sum_apply, BarEndpoint.barMapLinear,
    LinearMap.coe_mk, AddHom.coe_mk, g, barMap_f] using e.symm

open Classical in
private theorem grid_succ (i : ℕ) (U : Finset C.Obj) (b : C.Obj) (hb : b ∈ U)
    (x : ((F.relativeLeftTerm L (i + 1)).obj b).V) :
    (∑ s ∈ grid U (i + 1), ((operator F L hC (i + 1) s).app b).f x) =
      barMapV false (F.relativeCofiber.right b)
        (fun a => ∑ s ∈ grid U i, ((operator F L hC i s).app a).f) x := by
  change (∑ s ∈ U ×ˢ grid U i, ((operator F L hC (i + 1) (s.1, s.2)).app b).f x) = _
  rw [Finset.sum_product_right]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (bar_sum _ _ _ _ x)
  let f := F.relativeCofiber.mapTensorLeft (operator F L hC i s)
  exact (Finset.sum_congr rfl fun v _ => atVertex_apply hC v f b x).trans
    (Finset.sum_ite_eq_of_mem U b (fun _ => (f.app b).f x) hb)

private theorem eventually_mem {α : Type} (a : α) : ∀ᶠ U : Finset α in atTop, a ∈ U :=
  (eventually_ge_atTop ({a} : Finset α)).mono fun _ h => h (Finset.mem_singleton_self a)

open Classical in
private theorem eventually_grid : ∀ i a (x : ((F.relativeLeftTerm L i).obj a).V),
    ∀ᶠ U : Finset C.Obj in atTop,
      (∑ s ∈ grid U i, ((operator F L hC i s).app a).f) x = x
  | 0, a, x => (eventually_mem a).mono fun U ha => by
      change (∑ s ∈ U, ((operator F L hC 0 s).app a).f) x = x
      rw [LinearMap.sum_apply]
      simp only [operator, atVertex_apply, Finset.sum_ite_eq, ha, ↓reduceIte, GComplex.Hom.id,
        LinearMap.id_apply]
  | i + 1, b, x =>
    ((eventually_mem b).and (barMapV_eventually_id
      (F.relativeCofiber.right b) (F.relativeLeftTerm L i) _ (eventually_grid i) x)).mono
      fun U ⟨hb, h⟩ => (LinearMap.sum_apply _ _ _).trans ((grid_succ F L hC i U b hb x).trans h)

/-- The operator inducing the fixed-string class map on the tested derived
term of #806. It acts on all higher Tor classes (F 3022–3033). -/
def classOperator (M : C.RightModule) (i : ℕ) (s : Vertices C.Obj i) :=
  (barMap M (operator F L hC i s)).mapH

/-- Each cohomology class of the relative term is a finite sum of its
fixed-string components. All inner bar degrees are retained (F 3022–3033). -/
theorem exists_sum_classes (M : C.RightModule) (i : ℕ)
    (ξ : (barTensor M (F.relativeLeftTerm L i)).H) :
    ∃ t : Finset (Vertices C.Obj i), ∑ s ∈ t, classOperator F L hC M i s ξ = ξ :=
  let X := F.relativeLeftTerm L i
  let T := barTensor M X
  let ⟨x, hx, he⟩ := T.exists_cls ξ
  let ⟨U, hu⟩ := (barMapV_eventually_id M X _ (eventually_grid F L hC i) x).exists
  let t := grid U i
  let f := fun s => barMap M (operator F L hC i s)
  let c := fun s => (⟨(f s).f x, (f s).map_closed hx⟩ : T.cocycles)
  have split : ∑ s ∈ t, c s = (⟨x, hx⟩ : T.cocycles) := Subtype.ext
    ((map_sum T.cocycles.subtype c t).trans ((bar_sum M X t (operator F L hC i) x).trans hu))
  have sumClass := congrArg (Submodule.mkQ (T.coboundaries.comap T.cocycles.subtype)) split
  ⟨t, he ▸ (show ∑ s ∈ t, (f s).mapH (T.cls x hx) = T.cls x hx from
    (Finset.sum_congr rfl (fun s _ => (f s).mapH_cls x hx)).trans
      ((map_sum (Submodule.mkQ _) c t).symm.trans sumClass))⟩

/-- The ranges of the fixed-string class maps jointly generate in the sense
required by the signed width test (F 3039–3041). -/
theorem generates (M : C.RightModule) (i : ℕ) :
    (⨆ s, (classOperator F L hC M i s).toAddMonoidHom.range) = ⊤ :=
  top_unique fun ξ _ =>
    let ⟨_, ht⟩ := exists_sum_classes F L hC M i ξ
    ht ▸ AddSubgroup.sum_mem _ (fun s _ => (le_iSup
      (fun s => (classOperator F L hC M i s).toAddMonoidHom.range) s) ⟨ξ, rfl⟩)

open Classical in
private theorem operator_zero_at_last : ∀ {i} (s : Vertices C.Obj i)
    (_ : ∀ z : (L.obj (F.obj (last s))).V, z = 0) a x,
    ((operator F L hC i s).app a).f x = 0
  | 0, v, hz, a, x => (atVertex_apply hC v _ a x).trans
      (if ha : a = v then by subst a; exact (ite_eq_left rfl).trans (hz x)
       else by simp [ha])
  | i + 1, (v, s), hz, a, x =>
    have he : (fun b => ((operator F L hC i s).app b).f) = 0 :=
      funext fun b => LinearMap.ext (operator_zero_at_last s hz b)
    have inside : (barMap (F.relativeCofiber.right a) (operator F L hC i s)).f x = 0 :=
      (congrArg (fun f => barMapV false (F.relativeCofiber.right a) f x) he).trans
        (barMapV_zero false _ x)
    (atVertex_apply hC v _ a x).trans (by split <;> first | exact inside | rfl)

/-- A fixed string with a zero final coefficient contributes no cohomology
classes, even when the interior balances have higher Tor (F 3027–3033). -/
theorem classOperator_zero_of_last (M : C.RightModule) (i : ℕ) (s : Vertices C.Obj i)
    (hz : ∀ z : (L.obj (F.obj (last s))).V, z = 0) :
    classOperator F L hC M i s = 0 :=
  have he : (fun a => ((operator F L hC i s).app a).f) = 0 :=
    funext fun a => LinearMap.ext (operator_zero_at_last F L hC s hz a)
  LinearMap.ext fun ξ =>
    let ⟨x, hx, hξ⟩ := GComplex.exists_cls ξ
    let f := barMap M (operator F L hC i s)
    have chain : f.f x = 0 :=
      (congrArg (fun g => barMapV false M g x) he).trans (barMapV_zero false M x)
    hξ ▸ (f.mapH_cls x hx).trans
      ((cls_eq_zero_iff_exists _ _ _).2 ⟨0, (map_zero _).trans chain.symm⟩)

end RelativeString

end ExoticS4.DGCat

module

public import ExoticS4.Lib.Homological.Subcomplex
public import ExoticS4.Lib.Homological.RelativeBound

/-! # Good upper truncation in the homological grading -/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k] (A : GComplex k)

/-- The homogeneous pieces of the good upper truncation. -/
def upperPiece (n : ℤ) (p : ℤ × ℤ) : Submodule k A.V :=
  if p.1 < n then A.deg p.1 p.2
  else if p.1 = n then A.deg p.1 p.2 ⊓ A.cocycles else ⊥

private theorem upperPiece_le_deg (n : ℤ) (p : ℤ × ℤ) :
    A.upperPiece n p ≤ A.deg p.1 p.2 := by
  unfold upperPiece
  split_ifs <;> simp [inf_le_left]

private theorem mem_upperPiece_of_lt (n : ℤ) {h q : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) (hh : h < n) : x ∈ A.upperPiece n (h, q) := by
  simpa only [upperPiece, ite_eq_left hh] using hx

private theorem mem_upperPiece_of_closed (n : ℤ) {h q : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) (hh : h ≤ n) (hc : A.d x = 0) :
    x ∈ A.upperPiece n (h, q) := by
  rcases lt_or_eq_of_le hh with hlt | rfl
  · exact A.mem_upperPiece_of_lt n hx hlt
  · simpa [upperPiece] using
      (show x ∈ A.deg h q ⊓ A.cocycles from ⟨hx, hc⟩)

/-- Each projection of an element of the truncation lies in its corresponding piece. -/
theorem proj_mem_upperPiece (n : ℤ) (r : ℤ × ℤ) {x : A.V}
    (hx : x ∈ ⨆ p, A.upperPiece n p) : A.proj r x ∈ A.upperPiece n r :=
  Submodule.iSup_induction _ (motive := fun y => A.proj r y ∈ A.upperPiece n r) hx
    (fun p y hy => by
      by_cases hp : p = r
      · subst p
        rwa [A.proj_of_mem r (A.upperPiece_le_deg n r hy)]
      · rw [A.proj_of_mem_ne hp (A.upperPiece_le_deg n p hy)]
        exact zero_mem _)
    (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)

/-- Good cohomological truncation in `h`. The top degree consists of cycles,
and the original differential is retained (X l.6877–6885). -/
def upperTruncation (n : ℤ) : A.Subcomplex where
  carrier := ⨆ p, A.upperPiece n p
  sgn_mem := fun _ hx => Submodule.iSup_induction _
    (motive := fun y => A.sgn y ∈ ⨆ p, A.upperPiece n p) hx
    (fun p y hy => by
      rw [A.sgn_deg p.1 p.2 y (A.upperPiece_le_deg n p hy)]
      exact zsmul_mem (Submodule.mem_iSup_of_mem p hy) _)
    (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
  d_mem := fun _ hx => Submodule.iSup_induction _
    (motive := fun y => A.d y ∈ ⨆ p, A.upperPiece n p) hx
    (fun p y hy => by
      by_cases hp : p.1 < n
      · exact Submodule.mem_iSup_of_mem (p.1 + 1, p.2)
          (A.mem_upperPiece_of_closed n
            (A.d_deg _ _ _ (A.upperPiece_le_deg n p hy)) (by omega) (A.d_d y))
      · have hy' : A.d y = 0 := by
          by_cases hp' : p.1 = n
          · exact (show y ∈ A.deg p.1 p.2 ⊓ A.cocycles by
              simpa only [upperPiece, ite_eq_right hp, ite_eq_left hp'] using hy).2
          · rw [upperPiece, ite_eq_right hp, ite_eq_right hp', Submodule.mem_bot] at hy
            rw [hy, map_zero]
        rw [hy']
        exact zero_mem _)
    (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
  proj_mem := fun r _ hx => Submodule.mem_iSup_of_mem r (A.proj_mem_upperPiece n r hx)

/-- The good truncations are nested with the original grading and differential. -/
theorem upperTruncation_mono {n m : ℤ} (hnm : n ≤ m) :
    (A.upperTruncation n).carrier ≤ (A.upperTruncation m).carrier := by
  change (⨆ p, A.upperPiece n p) ≤ (⨆ p, A.upperPiece m p)
  refine iSup_le fun p x hx => Submodule.mem_iSup_of_mem p ?_
  by_cases hp : p.1 < m
  · exact A.mem_upperPiece_of_lt m (A.upperPiece_le_deg n p hx) hp
  · have hmn : m ≤ n ∨ n < p.1 := by omega
    rcases hmn with hmn | hnp
    · rwa [le_antisymm hnm hmn] at hx
    · rw [upperPiece, ite_eq_right (not_lt.mpr hnp.le), ite_eq_right (ne_of_gt hnp),
        Submodule.mem_bot] at hx
      rw [hx]
      exact zero_mem _

/-- Every chain lies in some good upper truncation. We allow the cutoff to move one
step above all the homogeneous summands of the chain (X l.6883–6884). -/
theorem upperTruncation_exhaustive (x : A.V) :
    ∃ n : ℕ, x ∈ (A.upperTruncation n).carrier := by
  classical
  obtain ⟨s, hs⟩ := A.exists_sum_proj x
  let n := s.sup (fun p => p.1.toNat + 1)
  refine ⟨n, ?_⟩
  rw [hs]
  apply Submodule.sum_mem
  intro p hp
  have h := Finset.le_sup (f := fun p : ℤ × ℤ => p.1.toNat + 1) hp
  exact Submodule.mem_iSup_of_mem p (A.mem_upperPiece_of_lt n (A.proj_mem p x) (by omega))

/-- The upper homological bound is visible directly on chains. -/
theorem upperTruncation_chain_zero (n h q : ℤ) (hn : n < h) :
    (A.upperTruncation n).complex.deg h q = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot k).mpr (Subtype.ext ?_)
  have hc := A.proj_mem_upperPiece n (h, q) x.property
  change (x : (A.upperTruncation n).carrier).val ∈ A.deg h q at hx
  rw [A.proj_of_mem (h, q) hx, upperPiece, ite_eq_right (not_lt.mpr hn.le),
    ite_eq_right (ne_of_gt hn)] at hc
  exact (Submodule.mem_bot k).mp hc

/-- The good upper truncation has cohomology in homological degrees at most its cutoff. -/
theorem upperTruncation_cohHLE (n : ℤ) : (A.upperTruncation n).complex.CohHLE n := by
  intro h q hn
  unfold Hdeg
  rw [A.upperTruncation_chain_zero n h q hn, Submodule.comap_bot, Submodule.ker_subtype,
    Submodule.map_bot]

/-- The good truncation embeds on cohomology. A homogeneous primitive of a
boundary in the truncation lies strictly below the cutoff (X l.6880–6884). -/
theorem upperTruncation_incl_mapH_injective (n : ℤ) :
    Function.Injective (A.upperTruncation n).incl.mapH := by
  let S := A.upperTruncation n
  have homogeneous {h q : ℤ} {ξ : S.complex.H} (hξ : ξ ∈ S.complex.Hdeg h q)
      (hz : S.incl.mapH ξ = 0) : ξ = 0 := by
    by_cases hh : n < h
    · rw [A.upperTruncation_cohHLE n h q hh, Submodule.mem_bot] at hξ
      exact hξ
    obtain ⟨x, hdx, hx, rfl⟩ := S.complex.exists_cls_of_mem_Hdeg hξ
    rw [S.incl.mapH_cls, cls_eq_zero_iff_exists] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨y, hy, hyx⟩ := A.exists_primitive_of_mem_deg (S.incl.deg_le _ _ hx) w hw
    exact (S.complex.cls_eq_zero_iff_exists x hdx).mpr
      ⟨⟨y, Submodule.mem_iSup_of_mem (h - 1, q)
        (A.mem_upperPiece_of_lt n hy (by omega))⟩, Subtype.ext hyx⟩
  apply (injective_iff_map_eq_zero _).2
  intro ξ hz
  obtain ⟨s, hs⟩ := S.complex.exists_sum_HProj ξ
  rw [hs]
  exact Finset.sum_eq_zero fun p _ => homogeneous (S.complex.HProj_mem p ξ)
    (by rw [S.incl.mapH_HProj, hz, map_zero])

/-- Upper truncation preserves lower bounds in diagonal degree (X l.6880–6884). -/
theorem upperTruncation_cohGE (n d : ℤ) (ha : A.CohGE d) :
    (A.upperTruncation n).complex.CohGE d :=
  CohGE.of_injective (A.upperTruncation n).incl (A.upperTruncation_incl_mapH_injective n) ha

/-- A closed homogeneous element at or below the cutoff lies in the truncation. -/
theorem mem_upperTruncation_of_closed (n : ℤ) {h q : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) (hh : h ≤ n) (hc : A.d x = 0) :
    x ∈ (A.upperTruncation n).carrier :=
  Submodule.mem_iSup_of_mem (h, q) (A.mem_upperPiece_of_closed n hx hh hc)

/-- If cohomology already satisfies the upper bound, good truncation is
a quasi-isomorphism (X l.6878–6880). -/
theorem upperTruncation_incl_quasiIso (n : ℤ) (hA : A.CohHLE n) :
    (A.upperTruncation n).incl.QuasiIso := by
  let S := A.upperTruncation n
  refine ⟨A.upperTruncation_incl_mapH_injective n, ?_⟩
  apply LinearMap.range_eq_top.mp
  refine top_unique fun ξ _ => ?_
  obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
  rw [hs]
  refine Submodule.sum_mem _ fun (h, q) _ => ?_
  have hξ := A.HProj_mem (h, q) ξ
  by_cases hh : n < h
  · rw [hA h q hh, Submodule.mem_bot] at hξ
    rw [hξ]
    exact zero_mem _
  obtain ⟨x, hx, hdeg, heq⟩ := A.exists_cls_of_mem_Hdeg hξ
  let x' : S.complex.V := ⟨x, A.mem_upperTruncation_of_closed n hdeg (le_of_not_gt hh) hx⟩
  exact ⟨S.complex.cls x' (Subtype.ext hx), heq⟩

/-- The differential vanishes on the top homological degree of the truncation. -/
theorem upperTruncation_top_closed (n q : ℤ) (x : (A.upperTruncation n).complex.V)
    (hx : x ∈ (A.upperTruncation n).complex.deg n q) :
    (A.upperTruncation n).complex.d x = 0 := by
  apply Subtype.ext
  change A.d x.val = 0
  have hx' : x.val ∈ A.deg n q := hx
  have hp := A.proj_mem_upperPiece n (n, q) x.property
  rw [A.proj_of_mem (n, q) hx'] at hp
  exact (show x.val ∈ A.deg n q ⊓ A.cocycles by simpa [upperPiece] using hp).2

variable {A} {B D : GComplex k}

/-- A map out of a graded tensor product with chain bounds (n) and (0)
lands in the good upper truncation if the top degrees are closed
(X l.6880–6883). -/
theorem Hom.tensor_mem_upperTruncation (n : ℤ) (f : Hom (A.tensor B) D)
    (boundA : ∀ h q, n < h → A.deg h q = ⊥)
    (boundB : ∀ h q, 0 < h → B.deg h q = ⊥)
    (closedA : ∀ q x, x ∈ A.deg n q → A.d x = 0)
    (z : (A.tensor B).V) : f.f z ∈ (D.upperTruncation n).carrier := by
  let S := (D.upperTruncation n).carrier.comap f.f
  refine (A.tensor B).mem_of_deg_le S (fun h q => tensorDeg_le A B
    (fun a b x y hx hy => ?_)) z
  change f.f (x ⊗ₜ[k] y) ∈ (D.upperTruncation n).carrier
  by_cases ha : n < a
  · rw [boundA a b ha, Submodule.mem_bot] at hx
    rw [hx, zero_tmul]
    change f.f (0 : (A.tensor B).V) ∈ _
    rw [map_zero]
    exact zero_mem _
  by_cases hb : 0 < h - a
  · rw [boundB (h - a) (q - b) hb, Submodule.mem_bot] at hy
    rw [hy, tmul_zero]
    change f.f (0 : (A.tensor B).V) ∈ _
    rw [map_zero]
    exact zero_mem _
  have hdeg := f.deg_le h q (tmul_mem_tensorDeg A B hx hy (by omega) (by omega))
  rcases lt_or_eq_of_le (show h ≤ n by omega) with hh | heq
  · exact Submodule.mem_iSup_of_mem (h, q) (D.mem_upperPiece_of_lt n hdeg hh)
  · subst h
    have han : a = n := by omega
    subst a
    apply D.mem_upperTruncation_of_closed n hdeg le_rfl
    apply f.map_closed
    have hdy := B.d_deg _ _ _ hy
    rw [boundB _ _ (by omega), Submodule.mem_bot] at hdy
    simp only [tensor_d_tmul, closedA b x hx, hdy, zero_tmul, tmul_zero, add_zero]
    rfl

/-- Corestrict a graded chain map whose image lands in a subcomplex. -/
def Hom.toSubcomplex {A B : GComplex k} (f : Hom A B) (S : B.Subcomplex)
    (hf : ∀ x, f.f x ∈ S.carrier) : Hom A S.complex where
  f := f.f.codRestrict S.carrier hf
  comm := LinearMap.ext fun x => Subtype.ext (f.comm_apply x)
  deg_le h q _ hx := f.deg_le h q hx

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open GComplex TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The chain-level condition on the ordinary source dg model in X l.6877–6881. -/
def NonpositiveHomological (C : DGCat k) : Prop :=
  ∀ a b h q, 0 < h → (C.Hom a b).deg h q = ⊥

/-- The nonpositive dg category with the original objects and good truncations of
its Hom complexes. Composition and identities restrict from the original category
(X l.6878–6881). -/
def nonpositiveModel (C : DGCat k) : DGCat k where
  Obj := C.Obj
  Hom a b := ((C.Hom a b).upperTruncation 0).complex
  comp a b c :=
    let f := (C.comp a b c).comp
      (((C.Hom b c).upperTruncation 0).incl.tensorMap ((C.Hom a b).upperTruncation 0).incl)
    f.toSubcomplex ((C.Hom a c).upperTruncation 0)
      (f.tensor_mem_upperTruncation 0 ((C.Hom b c).upperTruncation_chain_zero 0)
        ((C.Hom a b).upperTruncation_chain_zero 0) ((C.Hom b c).upperTruncation_top_closed 0))
  id a := ⟨C.id a, (C.Hom a a).mem_upperTruncation_of_closed 0 (C.id_deg a) le_rfl
    (C.id_closed a)⟩
  id_deg a := C.id_deg a
  id_closed a := Subtype.ext (C.id_closed a)
  id_comp a b f := Subtype.ext (C.id_comp a b f.val)
  comp_id a b f := Subtype.ext (C.comp_id a b f.val)
  assoc a b c e f g h := Subtype.ext (C.assoc a b c e f.val g.val h.val)

/-- The good truncation model is nonpositive on chains. -/
theorem nonpositiveModel_nonpositive (C : DGCat k) :
    C.nonpositiveModel.NonpositiveHomological :=
  fun a b => (C.Hom a b).upperTruncation_chain_zero 0

/-- The same-object inclusion of the nonpositive model preserves composition. -/
def nonpositiveModelIncl (C : DGCat k) : DGFunctor C.nonpositiveModel C where
  obj a := a
  map a b := ((C.Hom a b).upperTruncation 0).incl
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- The vanishing of positive Hom cohomology is sufficient to choose a chain-level
nonpositive dg model (X l.6878–6880). -/
theorem nonpositiveModelIncl_quasiFullyFaithful (C : DGCat k)
    (hC : ∀ a b, (C.Hom a b).CohHLE 0) : C.nonpositiveModelIncl.IsQuasiFullyFaithful :=
  fun a b => (C.Hom a b).upperTruncation_incl_quasiIso 0 (hC a b)

/-- Good truncation as a right dg submodule over a homologically nonpositive
dg category. The action is the restriction of the original action (X l.6880–6883). -/
def RightModule.upperTruncation (M : C.RightModule) (hC : C.NonpositiveHomological)
    (n : ℤ) : C.RightModule where
  obj a := ((M.obj a).upperTruncation n).complex
  act a b :=
    let f := (M.act a b).comp (((M.obj b).upperTruncation n).incl.tensorMap (Hom.id _))
    f.toSubcomplex ((M.obj a).upperTruncation n)
      (f.tensor_mem_upperTruncation n ((M.obj b).upperTruncation_chain_zero n)
        (hC a b) ((M.obj b).upperTruncation_top_closed n))
  act_id a x := Subtype.ext (M.act_id a x.val)
  act_act a b c f g x := Subtype.ext (M.act_act a b c f g x.val)

/-- The inclusion of a good upper truncation into the original right dg module. -/
def RightModule.upperTruncationIncl (M : C.RightModule) (hC : C.NonpositiveHomological)
    (n : ℤ) : (M.upperTruncation hC n).Hom M where
  app a := ((M.obj a).upperTruncation n).incl
  natural _ _ _ _ := rfl

/-- The right module maps between nested good upper truncations. -/
def RightModule.upperTruncationMap (M : C.RightModule) (hC : C.NonpositiveHomological)
    {n m : ℤ} (hnm : n ≤ m) : (M.upperTruncation hC n).Hom (M.upperTruncation hC m) where
  app a := ((M.obj a).upperTruncation n).mapTo _ ((M.obj a).upperTruncation_mono hnm)
  natural _ _ _ _ := rfl

/-- Good upper truncation preserves the lower diagonal cohomology bound of a test module. -/
theorem RightModule.upperTruncation_cohGE (M : C.RightModule)
    (hC : C.NonpositiveHomological) (n d : ℤ) (hM : M.CohGE d) :
    (M.upperTruncation hC n).CohGE d :=
  fun a => (M.obj a).upperTruncation_cohGE n d (hM a)

end ExoticS4.DGCat

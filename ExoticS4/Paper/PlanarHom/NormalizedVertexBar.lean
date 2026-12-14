import ExoticS4.Lib.Gl2.BrundanStroppel.MixedSaddles
import ExoticS4.Lib.Homological.DGCat.BarBalance
import ExoticS4.Lib.Strict.BarShuffleCore
import ExoticS4.Lib.Strict.RelativeFubini
import ExoticS4.Lib.Strict.TraceSlide
import ExoticS4.Paper.PlanarHom.SwapMid
import ExoticS4.Paper.PlanarHom.VertexEndAction

/-!
# Relative normalization for an edge with two vertex modules

At a cut disk of the ribbon spine, keep both vertex coefficients and
quotient the bar slots by the scalar identity at each matching
(X, lines 4033–4035 and 4059–4062).
-/

noncomputable section

namespace ExoticS4.PlanarHom

open DGCat Strict Strict.Trace TensorProduct

variable {k : Type} [Field k] {C : DGCat k}

/-- The coefficient bimodule for a two-sided bar. Its value at `(b,a)`
is the tensor product of the right vertex value at `b` and the left
vertex value at `a` (X, lines 4033–4039). -/
def vertexBimodule (M : C.RightModule) (L : C.LeftModule) : Bimodule C C :=
  (((Bimodule.ofRightModule M).boxtimes (Bimodule.ofLeftModule L)).restrictSource
    (inrFunctor C (scalar k) (scalarObj k))).restrictTarget
      (inlFunctor (scalar k) C (scalarObj k))

variable (M : C.RightModule) (L : C.LeftModule)

private theorem vertexBimodule_actL {a b c : C.Obj} {q j s : ℤ}
    {f : (C.Hom a b).V} {m : (M.obj c).V} (x : (L.obj a).V)
    (hf : f ∈ (C.Hom a b).deg 0 q) (hm : m ∈ (M.obj c).deg j s) :
    ((vertexBimodule M L).left c).actL a b f (m ⊗ₜ[k] x) =
      m ⊗ₜ[k] L.actL a b f x := by
  change (boxtimesActHom ((Bimodule.ofRightModule M).left c) L
    (scalarObj k, a) (scalarObj k, b)).f
      (((scalar k).id (scalarObj k) ⊗ₜ[k] f) ⊗ₜ[k] (m ⊗ₜ[k] x)) = _
  refine (boxtimesActHom_tmul ((Bimodule.ofRightModule M).left c) L
    (scalarObj k, a) (scalarObj k, b) ((scalar k).id (scalarObj k)) x hf hm).trans ?_
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  exact congrArg (fun z => z ⊗ₜ[k] L.actL a b f x)
    (((Bimodule.ofRightModule M).left c).id_act (scalarObj k) m)

private theorem vertexBimodule_actR {a b c : C.Obj} {q j s : ℤ}
    {f : (C.Hom a b).V} (m : (M.obj b).V) {x : (L.obj c).V}
    (hf : f ∈ (C.Hom a b).deg 0 q) (hx : x ∈ (L.obj c).deg j s) :
    ((vertexBimodule M L).right c).actR a b (m ⊗ₜ[k] x) f =
      M.actR a b m f ⊗ₜ[k] x := by
  let N := (Bimodule.ofLeftModule L).right c
  refine (boxtimesRightActHom_tmul M N (a, scalarObj k) (b, scalarObj k)
    m ((scalar k).id (scalarObj k)) hx hf).trans ?_
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
  exact congrArg (fun z => M.actR a b m f ⊗ₜ[k] z) (N.act_id (scalarObj k) x)

/-- A string of closed disk arrows of homological degree zero, indexed by
its endpoints and length (X, lines 4033–4043). -/
inductive VertexBarWord (C : DGCat k) : C.Obj → C.Obj → ℕ → Type
  | nil (a : C.Obj) : VertexBarWord C a a 0
  | cons {a b c : C.Obj} {n : ℕ} {q : ℤ} (f : DiskArrow (C := C) b c q)
      (tail : VertexBarWord C a b n) : VertexBarWord C a c (n + 1)

namespace VertexBarWord

variable {a b c : C.Obj} {n : ℕ}

/-- Evaluate a bar word before normalizing its letter slots
(X, lines 4033–4035). -/
def rawTail (L : C.LeftModule) :
    {a b : C.Obj} → {n : ℕ} → VertexBarWord C a b n → (L.obj a).V → (barT L n b).V
  | _, _, _, .nil _, x => x
  | _, _, _, .cons f tail, x =>
      barGen C (barT L _) _ _ f.val (tail.rawTail L x)

private theorem rawTail_closed (w : VertexBarWord C a b n) {x : (L.obj a).V}
    (hx : (L.obj a).d x = 0) : (barT L n b).d (w.rawTail L x) = 0 := by
  induction w with
  | nil => exact hx
  | cons f tail ih =>
    change (barStep C (barT L _) _).d
      (barGen C (barT L _) _ _ f.val (tail.rawTail L x)) = _
    simp only [barStep_d_gen, f.closed, ih, map_zero, LinearMap.zero_apply, neg_zero, sub_zero]
    rfl

private theorem rawTail_mem (w : VertexBarWord C a b n) {x : (L.obj a).V} {j q : ℤ}
    (hx : x ∈ (L.obj a).deg j q) : ∃ r, w.rawTail L x ∈ (barT L n b).deg (j - n) r := by
  induction w with
  | nil => exact ⟨q, by rw [Nat.cast_zero, sub_zero]; exact hx⟩
  | cons f tail ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨_, barGen_mem (h₁ := -1) (barT L _) _ _ (by simpa using f.deg) hr ?_ rfl⟩
    push_cast
    omega

/-- The signed sum of the internal faces and the action at the source end.
Adding a letter first gives its composition with the next letter, and
reverses the signs of the faces deeper in the string (X, lines 4060–4062
and 4073–4085). -/
def noncyclicFaces (L : C.LeftModule) : {a b : C.Obj} → {n : ℕ} →
    VertexBarWord C a b (n + 1) → (L.obj a).V → (barT L n b).V
  | _, _, _, .cons f (.nil _), x => L.actL _ _ f.val x
  | _, _, _, .cons (c := c) f (.cons (n := n) g tail), x =>
      (.cons (f.comp g) tail : VertexBarWord C _ _ _).rawTail L x -
        (show (barT L (n + 1) c).V from barGen C (barT L n) _ _ f.val
          ((.cons g tail : VertexBarWord C _ _ _).noncyclicFaces L x))

private theorem barFace_rawTail (w : VertexBarWord C a b (n + 1)) (x : (L.obj a).V) :
    barFace L n b (w.rawTail L x) = w.noncyclicFaces L x := by
  induction n generalizing b with
  | zero =>
    cases w with
    | cons f tail => cases tail; exact barFaceZero_gen L _ _ f.val x
  | succ n ih =>
    cases w with
    | cons f tail =>
      cases tail with
      | cons g tail =>
        change barFaceStep C (barT L n) (barFace L n) _
          (barGen C (barT L (n + 1)) _ _ f.val (rawTail L (.cons g tail) x)) = _
        erw [barFaceStep_gen, ih, (C.Hom _ _).sgn_deg 0 _ _ f.deg]
        erw [show rawTail L (.cons g tail) x =
          barGen C (barT L n) _ _ g.val (rawTail L tail x) from rfl, barMulL_gen,
          (C.Hom _ _).sgn_deg 0 _ _ f.deg]
        simp only [Int.negOnePow_zero, Units.val_one, one_zsmul]
        rfl

/-- Insert a disk arrow at the source end of the word (X, lines 4069–4074). -/
def prepend {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q) :
    {c : C.Obj} → {n : ℕ} → VertexBarWord C b c n → VertexBarWord C a c (n + 1)
  | _, _, .nil _ => .cons f (.nil _)
  | _, _, .cons g tail => .cons g (prepend f tail)

/-- The internal faces retain both vertex values. On adjacent letters they
use the disk composition, with the alternating signs from the target end
(X, lines 4060–4062 and 4082–4083). -/
def internalFaces (L : C.LeftModule) : {a b : C.Obj} → {n : ℕ} →
    VertexBarWord C a b (n + 1) → (L.obj a).V → (barT L n b).V
  | _, _, _, .cons _ (.nil _), _ => 0
  | _, _, _, .cons (c := c) f (.cons (n := n) g tail), x =>
      (.cons (f.comp g) tail : VertexBarWord C _ _ _).rawTail L x -
        (show (barT L (n + 1) c).V from barGen C (barT L n) _ _ f.val
          ((.cons g tail : VertexBarWord C _ _ _).internalFaces L x))

/-- After the internal compositions, the remaining noncyclic face acts on
the source vertex with sign `(-1)^n`, where `n` counts the retained letters
(X, lines 4060–4062 and 4073–4083). -/
theorem noncyclicFaces_prepend {q : ℤ} (f : DiskArrow (C := C) a b q)
    (w : VertexBarWord C b c n) (x : (L.obj a).V) :
    (w.prepend f).noncyclicFaces L x = (w.prepend f).internalFaces L x +
      (-1 : ℤ) ^ n • w.rawTail L (L.actL a b f.val x) := by
  induction w with
  | nil =>
    simp only [prepend, noncyclicFaces, internalFaces, rawTail, pow_zero]
    exact (zero_add _).symm.trans (congrArg (fun z => 0 + z) (one_smul ℤ _).symm)
  | cons g tail ih =>
    cases tail with
    | nil =>
      dsimp only [prepend, rawTail]
      erw [noncyclicFaces, internalFaces, noncyclicFaces, internalFaces, map_zero, sub_zero]
      change _ - _ = _ + (-1 : ℤ) • _
      erw [neg_one_zsmul, sub_eq_add_neg]
    | cons h tail =>
      simp only [prepend] at ih
      dsimp only [prepend]
      erw [noncyclicFaces, internalFaces, ih, map_add, map_zsmul]
      simp only [pow_succ, mul_neg, mul_one, neg_zsmul, neg_neg]
      simp only [rawTail]
      abel

variable (B : Bimodule C C)

private theorem rawRightTail_word {d : C.Obj} (w : VertexBarWord C a b n)
    (x : (B.obj c a).V) (f : (C.Hom d c).V) :
    rawRightTail B d c n b (w.rawTail (B.left c) x) f =
      w.rawTail (B.left d) ((B.right a).actR d c x f) := by
  induction w with
  | nil => rfl
  | cons g tail ih =>
    exact (rawRightTail_gen B _ _ _ _ _ g.val (rawTail (B.left c) tail x) f).trans
      (congrArg (fun z => barGen C (barT (B.left _) _) _ _ g.val z) ih)

/-- Insert a based layer and normalize its letter slots (X, lines 4033–4035). -/
def normalizeClosedTail (n : ℕ) (b : C.Obj) : (barT (B.left b) n b).V →ₗ[k] Chains B :=
  normalize B ∘ₗ GComplex.sumIncl (rawLayerComplex B) n ∘ₗ
    GComplex.sumIncl (fun d => barT (B.left d) n d) b

/-- The normalized tensor represented by the given letters and two vertex
values in the coefficient (X, lines 4033–4039). -/
def normalized (w : VertexBarWord C a b n) (x : (B.obj b a).V) : Chains B :=
  normalizeClosedTail B n b (w.rawTail (B.left b) x)

/-- In every positive length, the normalized bar differential on a closed
coefficient is the alternating noncyclic face sum minus the action of the
outermost letter at the target vertex. This formula normalizes the output
of each face and retains the shortened matching string at that face
(X, lines 4060–4062 and 4073–4085). -/
theorem d_normalized_cons {q j s : ℤ} (f : DiskArrow (C := C) b c q)
    (w : VertexBarWord C a b n) {x : (B.obj c a).V}
    (hx : x ∈ (B.obj c a).deg j s) (hdx : (B.obj c a).d x = 0) :
    (complex B).d ((.cons f w : VertexBarWord C a c (n + 1)).normalized B x) =
      normalizeClosedTail B n c ((.cons f w : VertexBarWord C a c (n + 1)).noncyclicFaces
        (B.left c) x) - w.normalized B ((B.right a).actR b c x f.val) := by
  let t := w.rawTail (B.left c) x
  obtain ⟨_, ht⟩ := rawTail_mem (B.left c) w hx
  have hdt := rawTail_closed (B.left c) w hdx
  change (complex B).d ((normalizeChainHom B).f
    (GComplex.sumIncl (rawLayerComplex B) (n + 1) (rawGen B n c b f.val t))) = _
  erw [← (normalizeChainHom B).comm_apply]
  change normalize B ((rawInternalComplex B).d
      (GComplex.sumIncl _ (n + 1) (rawGen B n c b f.val t)) +
      rawBoundary B (GComplex.sumIncl _ (n + 1) (rawGen B n c b f.val t))) = _
  erw [GComplex.sum_d_incl, rawGen_d, f.closed, show (barT (B.left c) n b).d t = 0 from hdt]
  let g := barGen C (barT (B.left c) n) c b
  let i := GComplex.sumIncl (fun a => barT (B.left a) (n + 1) a) c
  have hzeroF : rawGen B n c b 0 t = 0 :=
    (congrArg i (LinearMap.congr_fun (map_zero g) t)).trans (map_zero i)
  have hzeroT : rawGen B n c b ((C.Hom b c).sgn f.val) 0 = 0 :=
    map_zero (i ∘ₗ g ((C.Hom b c).sgn f.val))
  erw [hzeroF, hzeroT, neg_zero, sub_zero, map_zero, zero_add, rawBoundary_incl_succ]
  change normalize B (GComplex.sumIncl _ n
    (rawNoncyclic B n (rawGen B n c b f.val t) +
      rawCyclic B n (rawGen B n c b f.val t))) = _
  erw [rawNoncyclic_gen, rawCyclic_gen, rawRotate_tmul B n c b f.deg ht]
  have hface := barFace_rawTail (B.left c) (.cons f w) x
  erw [show barFace (B.left c) n c (barGen C (barT (B.left c) n) c b f.val t) = _
    from hface, rawRightTail_word]
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, ← sub_eq_add_neg,
    map_sub, normalizeClosedTail, normalized, LinearMap.comp_apply]

/-- In a normalized bar with at least two letters, the two vertex actions
and the internal compositions give separate contributions at every length.
The signed endpoint terms leave the entire intervening word unchanged
(X, lines 4060–4062 and 4073–4085). -/
theorem d_vertexWord {d : C.Obj} {q r u v : ℤ}
    (f : DiskArrow (C := C) a b q) (w : VertexBarWord C b c n) (g : DiskArrow (C := C) c d r)
    {m : (M.obj d).V} {x : (L.obj a).V}
    (hm : m ∈ (M.obj d).deg 0 u) (hx : x ∈ (L.obj a).deg 0 v)
    (hdm : (M.obj d).d m = 0) (hdx : (L.obj a).d x = 0) :
    let B := vertexBimodule M L
    let word := (.cons g w : VertexBarWord C b d (n + 1)).prepend f
    (complex B).d (word.normalized B (m ⊗ₜ[k] x)) =
      normalizeClosedTail B (n + 1) d (word.internalFaces (B.left d) (m ⊗ₜ[k] x)) +
        (-1 : ℤ) ^ (n + 1) •
          (.cons g w : VertexBarWord C b d (n + 1)).normalized B (m ⊗ₜ[k] L.actL a b f.val x) -
        (w.prepend f).normalized B (M.actR c d m g.val ⊗ₜ[k] x) := by
  let B := vertexBimodule M L
  have hmx : (m ⊗ₜ[k] x : (B.obj d a).V) ∈ (B.obj d a).deg 0 (u + v) :=
    GComplex.tmul_mem_tensorDeg _ _ hm hx (zero_add _) rfl
  dsimp only
  erw [d_normalized_cons B g (w.prepend f) hmx (GComplex.tensor_closed hdm hdx)]
  have h := noncyclicFaces_prepend (B.left d) f (.cons g w) (m ⊗ₜ[k] x)
  change noncyclicFaces (B.left d) (.cons g (w.prepend f)) _ = _ at h
  erw [h, map_add, map_zsmul, vertexBimodule_actL M L x f.deg hm,
    vertexBimodule_actR M L m g.deg hx]
  rfl

/-- An internal composition of two weight-one letters has zero projection
onto the weight-one reduced slot used for the endpoint-face coefficients
(X, lines 4055–4058 and 4082–4085). -/
theorem reduced_weightOne_proj_comp (f : DiskArrow (C := C) a b 1)
    (g : DiskArrow (C := C) b c 1) :
    (reducedComplex C a c).proj (0, 1) (reduce C a c (g.comp f).val) = 0 :=
  (reducedComplex C a c).proj_of_mem_ne
    (show ((0, 2) : ℤ × ℤ) ≠ (0, 1) by decide)
    ((reduceHom C a c).deg_le _ _ (g.comp f).deg)

end VertexBarWord

end ExoticS4.PlanarHom

namespace ExoticS4.PlanarHom.VertexEndSurgery

open CategoryTheory DGCat Equiv Gl2 Gl2.Annular Strict.Trace TensorProduct

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} {n : ℕ} (hT : Transcendental k P.teeVal) (r : ExoticS4.Matching n)

/-- The undotted basis arrow of the reduced matching disk (X, lines 3987–3996). -/
def undotted (a b : ExoticS4.Matching n) : ((matchingDisk hT r).Hom a b).V :=
  Arc₀.dotted₀ hT (ExoticS4.Matching.toArc P k r a) (ExoticS4.Matching.toArc P k r b) ∅

open Classical in
private theorem undotted_deg {a b : ExoticS4.Matching n} {p q : ExoticS4.Matching.Evens n}
    (hpq : p ≠ q) (h : a.evenPerm b = swap p q) :
    undotted hT r a b ∈ ((matchingDisk hT r).Hom a b).deg 0 1 := by
  change _ ∈ Arc₀.homDeg hT (ExoticS4.Matching.toArc P k r a) (ExoticS4.Matching.toArc P k r b) 1
  rw [Arc₀.homDeg_eq_span_image]
  exact Submodule.subset_span ⟨∅, Arc₀.degree_empty_of_swap
    ((ExoticS4.Matching.toArc_perm a b P k r).trans h) hpq, rfl⟩

private theorem digonState_zero (a : ExoticS4.Matching n) (p q : ExoticS4.Matching.Evens n) :
    digonState hT (ExoticS4.Matching.toArc P k r a) p q 0 0 = (matchingDisk hT r).id a := by
  exact Annular.dotted_empty_id hT (ExoticS4.Matching.toArc P k r a)


open Classical in
/-- The closed quantum-degree-one letter at a flip of the matching disk
(X, lines 4055–4058). -/
def flipArrow {a b : ExoticS4.Matching n} {p q : ExoticS4.Matching.Evens n}
    (hpq : p ≠ q) (h : a.evenPerm b = swap p q) :
    DiskArrow (C := matchingDisk hT r) a b 1 :=
  ⟨undotted hT r a b, undotted_deg hT r hpq h, rfl⟩

open Classical in
/-- For the straight vertex shared by two distinct incident edges, use
the diagonal matching bimodule. Applying an undotted flip at each port
to the same digons gives the computed two-port state in either order
(X, lines 4083–4098). -/
theorem matchingDisk_twoPortActions {a b : ExoticS4.Matching n}
    {p q : ExoticS4.Matching.Evens n} (hpq : p ≠ q) (hflip : b.evenPerm a = swap p q) :
    let C := matchingDisk hT r
    let V := Strict.Bimodule.diagonal C
    let f := undotted hT r b a
    let g := undotted hT r a b
    let state := twoPortSewnUndottedState hT (ExoticS4.Matching.toArc P k r b) p q
    (V.left b).actL a b g ((V.right a).actR b a (C.id a) f) = state ∧
      (V.right b).actR b a ((V.left a).actL a b g (C.id a)) f = state := by
  let C := matchingDisk hT r
  let f := undotted hT r b a
  let g := undotted hT r a b
  let A := ExoticS4.Matching.toArc P k r
  let state := twoPortSewnUndottedState hT (A b) p q
  change C.compL b a b g (C.compL b a a (C.id a) f) = state ∧
    C.compL b a b (C.compL a a b g (C.id a)) f = state
  erw [C.id_compL b a f, C.compL_id a b g]
  have h : C.compL b a b g f = state :=
    opposite_flips_eq_twoPortSewn hT (A b) (A a) p q hpq
      ((ExoticS4.Matching.toArc_perm b a P k r).trans hflip)
  exact ⟨h, h⟩

open Classical in
/-- On straight two-port vertex closures, the endpoint comparisons with the
marked blue saddle hold with an arbitrary intervening normalized word.
The first endpoint uses the ordinary marking with sign `(-1)^(n+1)`.
The last uses the reflected marking with sign `-1`, in the suspension
convention of the cyclic complex (X, lines 4030–4039 and 4073–4085). -/
theorem matchingDisk_d_vertexWord {a b c d : ExoticS4.Matching n}
    {p q u v : ExoticS4.Matching.Evens n} (hpq : p ≠ q) (huv : u ≠ v)
    (h₁ : a.evenPerm b = swap p q) (h₂ : c.evenPerm d = swap u v)
    {length : ℕ} (w : VertexBarWord (matchingDisk hT r) b c length) :
    let C := matchingDisk hT r
    let B := vertexBimodule (C.coyoneda d) (C.yoneda a)
    let first := flipArrow hT r hpq h₁
    let last := flipArrow hT r huv h₂
    let A := ExoticS4.Matching.toArc P k r
    let word := (VertexBarWord.cons last w).prepend first
    (complex B).d (word.normalized B (C.id d ⊗ₜ[k] C.id a)) =
      VertexBarWord.normalizeClosedTail B (length + 1) d
        (word.internalFaces (B.left d) (C.id d ⊗ₜ[k] C.id a)) +
        (-1 : ℤ) ^ (length + 1) • (VertexBarWord.cons last w).normalized B
          (C.id d ⊗ₜ[k] mergedState hT (A a) (A b) p 0 0) -
        (w.prepend first).normalized B
          (reflectedMergedState hT (A c) (A d) u 0 0 ⊗ₜ[k] C.id a) := by
  let C := matchingDisk hT r
  let A := ExoticS4.Matching.toArc P k r
  let first := flipArrow hT r hpq h₁
  let last := flipArrow hT r huv h₂
  refine (VertexBarWord.d_vertexWord (C.coyoneda d) (C.yoneda a) first w last
    (C.id_deg d) (C.id_deg a) (C.id_closed d) (C.id_closed a)).trans ?_
  have hleft := digons_comp_flip hT (A a) (A b) p q hpq
    ((ExoticS4.Matching.toArc_perm a b P k r).trans h₁) 0 0
  rw [digonState_zero hT r a p q] at hleft
  have hright := flip_comp_reflected_digons hT (A c) (A d) u v huv
    ((ExoticS4.Matching.toArc_perm c d P k r).trans h₂) 0 0
  rw [digonState_zero hT r d u v] at hright
  rw [show (C.yoneda a).actL a b first.val (C.id a) = _ from hleft,
    show (C.coyoneda d).actR c d (C.id d) last.val = _ from hright]

open Classical in
/-- Two distinct undotted flips on one edge give a normalized internal
face of coefficient one. Both endpoint terms are the marked undotted
merge of the two digons. Different-track flips are a special case
(X, lines 4073–4085 and 4115–4119). -/
theorem matchingDisk_twoFlipBoundary {a b c : ExoticS4.Matching n}
    {p q u v : ExoticS4.Matching.Evens n} (hpq : p ≠ q) (huv : u ≠ v)
    (h₁ : a.evenPerm b = swap p q) (h₂ : b.evenPerm c = swap u v)
    (hne : swap p q ≠ swap u v) :
    let C := matchingDisk hT r
    let B := vertexBimodule (C.coyoneda c) (C.yoneda a)
    let A := ExoticS4.Matching.toArc P k r
    let first := flipArrow hT r hpq h₁
    let last := flipArrow hT r huv h₂
    let word := VertexBarWord.cons last (VertexBarWord.cons first (VertexBarWord.nil (C := C) a))
    (complex B).d (word.normalized B (C.id c ⊗ₜ[k] C.id a)) =
      insertOne B c a (undotted hT r a c) (C.id c ⊗ₜ[k] C.id a) -
        (VertexBarWord.cons last (VertexBarWord.nil (C := C) b)).normalized B
          (C.id c ⊗ₜ[k] mergedState hT (A a) (A b) p 0 0) -
        (VertexBarWord.cons first (VertexBarWord.nil (C := C) a)).normalized B
          (reflectedMergedState hT (A b) (A c) u 0 0 ⊗ₜ[k] C.id a) := by
  let C := matchingDisk hT r
  let B := vertexBimodule (C.coyoneda c) (C.yoneda a)
  let first := flipArrow hT r hpq h₁
  let last := flipArrow hT r huv h₂
  refine (matchingDisk_d_vertexWord hT r hpq huv h₁ h₂ (VertexBarWord.nil (C := C) b)).trans ?_
  simp only [VertexBarWord.prepend]
  erw [VertexBarWord.internalFaces, VertexBarWord.internalFaces, map_zero, sub_zero]
  have hcomp : (last.comp first).val = undotted hT r a c :=
    Arc₀.dotted₀_empty_comp_of_swap_ne hT
      ((ExoticS4.Matching.toArc_perm a b P k r).trans h₁)
      ((ExoticS4.Matching.toArc_perm b c P k r).trans h₂) huv hne
  have hinternal : VertexBarWord.normalizeClosedTail B 1 c
      ((VertexBarWord.cons (last.comp first) (VertexBarWord.nil (C := C) a)).rawTail
        (B.left c) (C.id c ⊗ₜ[k] C.id a)) =
        insertOne B c a (undotted hT r a c) (C.id c ⊗ₜ[k] C.id a) := by
    change normalize B (GComplex.sumIncl _ 1
      (rawGen B 0 c a (last.comp first).val (C.id c ⊗ₜ[k] C.id a))) = _
    erw [normalize_incl, normalizeLayer_rawGen, hcomp]
    rfl
  erw [hinternal, pow_one, neg_one_zsmul, ← sub_eq_add_neg]

open Classical in
private theorem evenPerm_ne_of_tracks {a b c : ExoticS4.Matching n} {τ : Fin (2 * n) → ℕ}
    (ha : ((ExoticS4.Matching.equivPlanarHom n) a).Preserves τ)
    (hb : ((ExoticS4.Matching.equivPlanarHom n) b).Preserves τ)
    (hc : ((ExoticS4.Matching.equivPlanarHom n) c).Preserves τ)
    (hab : ((ExoticS4.Matching.equivPlanarHom n) a).IsFlip
      ((ExoticS4.Matching.equivPlanarHom n) b))
    (hbc : ((ExoticS4.Matching.equivPlanarHom n) b).IsFlip
      ((ExoticS4.Matching.equivPlanarHom n) c))
    (hne : letterLabel τ ((ExoticS4.Matching.equivPlanarHom n) a)
        ((ExoticS4.Matching.equivPlanarHom n) b) ≠
      letterLabel τ ((ExoticS4.Matching.equivPlanarHom n) b)
        ((ExoticS4.Matching.equivPlanarHom n) c)) : a.evenPerm b ≠ b.evenPerm c := by
  obtain ⟨p, q, hpq, hp⟩ := ExoticS4.Matching.isFlip_iff_evenPerm_eq_swap.1 hab
  intro h
  have hp' : p.val ≠ (a.evenPerm b p).val := by
    rw [hp, swap_apply_left]
    exact fun he => hpq (Subtype.ext he)
  have hfirst := (hab.label_spec ha hb).1 (a.σ p.val) (by
    change a.σ (a.σ p.val) ≠ (a.evenPerm b p).val
    rw [a.σ_σ]
    exact hp')
  have hsecond := (hbc.label_spec hb hc).1 (b.σ p.val) (by
    change b.σ (b.σ p.val) ≠ (b.evenPerm c p).val
    rw [b.σ_σ, ← h]
    exact hp')
  exact hne (hfirst.symm.trans ((ha p.val).trans ((hb p.val).symm.trans hsecond)))

/-- For adjacent flips on different tracks, the product is the undotted
basis arrow between the two retained matchings. Thus the product in the
internal face of a longer normalized word needs no further saddle
coefficient (X, lines 4115–4119). -/
theorem matchingDisk_crossProduct {a b c : ExoticS4.Matching n} {τ : Fin (2 * n) → ℕ}
    (ha : ((ExoticS4.Matching.equivPlanarHom n) a).Preserves τ)
    (hb : ((ExoticS4.Matching.equivPlanarHom n) b).Preserves τ)
    (hc : ((ExoticS4.Matching.equivPlanarHom n) c).Preserves τ)
    (hab : ((ExoticS4.Matching.equivPlanarHom n) a).IsFlip
      ((ExoticS4.Matching.equivPlanarHom n) b))
    (hbc : ((ExoticS4.Matching.equivPlanarHom n) b).IsFlip
      ((ExoticS4.Matching.equivPlanarHom n) c))
    (hne : letterLabel τ ((ExoticS4.Matching.equivPlanarHom n) a)
        ((ExoticS4.Matching.equivPlanarHom n) b) ≠
      letterLabel τ ((ExoticS4.Matching.equivPlanarHom n) b)
        ((ExoticS4.Matching.equivPlanarHom n) c)) :
    let C := matchingDisk hT r
    C.compL a b c (undotted hT r b c) (undotted hT r a b) = undotted hT r a c ∧
      reduce C a c (undotted hT r a c) ≠ 0 := by
  classical
  let C := matchingDisk hT r
  have hdifferent := evenPerm_ne_of_tracks ha hb hc hab hbc hne
  obtain ⟨p, q, hpq, h₁⟩ := ExoticS4.Matching.isFlip_iff_evenPerm_eq_swap.1 hab
  obtain ⟨u, v, huv, h₂⟩ := ExoticS4.Matching.isFlip_iff_evenPerm_eq_swap.1 hbc
  refine ⟨Arc₀.dotted₀_empty_comp_of_swap_ne hT
    ((ExoticS4.Matching.toArc_perm a b P k r).trans h₁)
    ((ExoticS4.Matching.toArc_perm b c P k r).trans h₂) huv
    (h₁ ▸ h₂ ▸ hdifferent), ?_⟩
  have hac : a ≠ c := by
    intro h
    subst c
    have hinv : (a.evenPerm b)⁻¹ = b.evenPerm a := by
      apply inv_eq_of_mul_eq_one_left
      refine Equiv.ext fun i => Subtype.ext ?_
      change a.σ (b.σ (b.σ (a.σ i.val))) = i.val
      rw [b.σ_σ, a.σ_σ]
    exact hdifferent (by rw [← hinv, h₁, swap_inv])
  intro hzero
  have hmem := (Submodule.Quotient.mk_eq_zero _).1 hzero
  rw [identities_eq_bot C hac] at hmem
  exact (Arc₀.linearIndependent_dotted₀ hT _ _).ne_zero ∅ ((Submodule.mem_bot k).1 hmem)

/-- The two restorative words from `swapMid` give the same reduced disk
arrow in the internal face, and its reduced class is nonzero
(X, lines 4115–4119). -/
theorem matchingDisk_crossProduct_swapMid {a b c : ExoticS4.Matching n} {τ : Fin (2 * n) → ℕ}
    (hτ : NonInterleaving τ)
    (ha : ((ExoticS4.Matching.equivPlanarHom n) a).Preserves τ)
    (hb : ((ExoticS4.Matching.equivPlanarHom n) b).Preserves τ)
    (hc : ((ExoticS4.Matching.equivPlanarHom n) c).Preserves τ)
    (hab : ((ExoticS4.Matching.equivPlanarHom n) a).IsFlip
      ((ExoticS4.Matching.equivPlanarHom n) b))
    (hbc : ((ExoticS4.Matching.equivPlanarHom n) b).IsFlip
      ((ExoticS4.Matching.equivPlanarHom n) c))
    (hne : letterLabel τ ((ExoticS4.Matching.equivPlanarHom n) a)
        ((ExoticS4.Matching.equivPlanarHom n) b) ≠
      letterLabel τ ((ExoticS4.Matching.equivPlanarHom n) b)
        ((ExoticS4.Matching.equivPlanarHom n) c)) :
    let C := matchingDisk hT r
    let e := ExoticS4.Matching.equivPlanarHom n
    let b' := e.symm (swapMid hτ (e a) (e c) (letterLabel τ (e b) (e c)) ha hc)
    reduce C a c (C.compL a b c (undotted hT r b c) (undotted hT r a b)) =
      reduce C a c (C.compL a b' c (undotted hT r b' c) (undotted hT r a b')) ∧
      reduce C a c (C.compL a b c (undotted hT r b c) (undotted hT r a b)) ≠ 0 := by
  let e := ExoticS4.Matching.equivPlanarHom n
  let b' := e.symm (swapMid hτ (e a) (e c) (letterLabel τ (e b) (e c)) ha hc)
  have he : e b' = swapMid hτ (e a) (e c) (letterLabel τ (e b) (e c)) ha hc :=
    e.apply_symm_apply _
  have hb' : (e b').Preserves τ := he.symm ▸ swapMid_preserves hτ ha hc
  have hab' : (e a).IsFlip (e b') := he.symm ▸ isFlip_swapMid_left hτ ha hc hb hab hbc rfl hne
  have hb'c : (e b').IsFlip (e c) := he.symm ▸ isFlip_swapMid_right hτ ha hc hb hab hbc rfl hne
  have hn' : letterLabel τ (e a) (e b') ≠ letterLabel τ (e b') (e c) := by
    rw [he, letterLabel_swapMid_left hτ ha hc hb hab hbc rfl hne,
      letterLabel_swapMid_right hτ ha hc hb hab hbc rfl hne]
    exact hne.symm
  obtain ⟨hprod, hnonzero⟩ := matchingDisk_crossProduct hT r ha hb hc hab hbc hne
  obtain ⟨hprod', _⟩ := matchingDisk_crossProduct hT r ha hb' hc hab' hb'c hn'
  exact ⟨congrArg (reduce (matchingDisk hT r) a c) (hprod.trans hprod'.symm),
    fun hz => hnonzero ((congrArg (reduce (matchingDisk hT r) a c) hprod).symm.trans hz)⟩

end ExoticS4.PlanarHom.VertexEndSurgery

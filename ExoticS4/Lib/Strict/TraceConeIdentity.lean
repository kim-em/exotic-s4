module

public import ExoticS4.Lib.Strict.TracePushforward

/-!
# The cyclic identity of a cone

F lines 2587–2601. The two block inclusions and projections of a cone are
graded maps. The differential of their length-one cyclic words includes
off-diagonal terms. The length-two word containing the cone arrow cancels
exactly these terms.

The resulting primitive lies in the actual cyclic Hochschild chain complex.
Its boundary also gives the identity after normalization or application of
a chain map into a coefficient complex.
-/

public noncomputable section

namespace ExoticS4.Strict.Trace

open DGCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C : DGCat k}

local notation "Δ" => Bimodule.diagonal C

private def wordZero (a : C.Obj) : (C.Hom a a).V →ₗ[k] RawChains Δ :=
  GComplex.sumIncl (rawLayerComplex Δ) 0 ∘ₗ
    GComplex.sumIncl (fun a => barT ((Bimodule.diagonal C).left a) 0 a) a

private def wordOne (a b : C.Obj) (f : (C.Hom b a).V) (x : (C.Hom a b).V) :
    RawChains Δ :=
  GComplex.sumIncl (rawLayerComplex Δ) 1 (rawGen Δ 0 a b f x)

private def wordTwo (a b c : C.Obj) (f : (C.Hom b a).V) (g : (C.Hom c b).V)
    (x : (C.Hom a c).V) : RawChains Δ :=
  GComplex.sumIncl (rawLayerComplex Δ) 2
    (rawGen Δ 1 a b f (barGen C ((Bimodule.diagonal C).left a).obj b c g x))

private theorem rawGen_zero_left (n : ℕ) (a b : C.Obj)
    (x : (barT ((Bimodule.diagonal C).left a) n b).V) :
    rawGen Δ n a b 0 x = 0 := by
  simp only [rawGen, map_zero, LinearMap.zero_apply]

private theorem rawGen_zero_right (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V) :
    rawGen Δ n a b f 0 = 0 := by
  simp only [rawGen, map_zero]

private theorem wordOne_zero_left (a b : C.Obj) (x : (C.Hom a b).V) :
    wordOne a b 0 x = 0 := by
  simp only [wordOne, rawGen_zero_left, map_zero]

private theorem wordOne_zero_right (a b : C.Obj) (f : (C.Hom b a).V) :
    wordOne a b f 0 = 0 := by
  simp only [wordOne, rawGen_zero_right, map_zero]

private theorem wordOne_neg (a b : C.Obj) (f : (C.Hom b a).V) (x : (C.Hom a b).V) :
    wordOne a b f (-x) = -wordOne a b f x := by
  simp only [wordOne, rawGen, map_neg]

private theorem raw_d_wordZero (a : C.Obj) (x : (C.Hom a a).V) :
    (rawComplex Δ).d (wordZero a x) = wordZero a ((C.Hom a a).d x) := by
  change (rawInternalComplex Δ).d (GComplex.sumIncl _ 0 (GComplex.sumIncl _ a x)) +
    rawBoundary Δ (GComplex.sumIncl _ 0 (GComplex.sumIncl _ a x)) = _
  rw [rawBoundary_incl_zero, add_zero, GComplex.sum_d_incl, GComplex.sum_d_incl]
  rfl

private theorem raw_d_wordOne (a b : C.Obj) {h q j r : ℤ} {f : (C.Hom b a).V}
    {x : (C.Hom a b).V} (hf : f ∈ (C.Hom b a).deg h q) (hx : x ∈ (C.Hom a b).deg j r) :
    (rawComplex Δ).d (wordOne a b f x) =
      -wordOne a b ((C.Hom b a).d f) x -
        wordOne a b ((C.Hom b a).sgn f) ((C.Hom a b).d x) +
        (wordZero a (C.compL a b a f x) -
          (Int.negOnePow (h * j) : ℤ) • wordZero b (C.compL b a b x f)) := by
  change (rawInternalComplex Δ).d (GComplex.sumIncl _ 1 (rawGen Δ 0 a b f x)) +
    rawBoundary Δ (GComplex.sumIncl _ 1 (rawGen Δ 0 a b f x)) = _
  rw [GComplex.sum_d_incl, rawGen_d, rawBoundary_incl_succ]
  change _ + GComplex.sumIncl _ 0
    (rawNoncyclic Δ 0 (rawGen Δ 0 a b f x) + rawCyclic Δ 0 (rawGen Δ 0 a b f x)) = _
  erw [rawNoncyclic_gen, rawCyclic_gen, rawRotate_tmul Δ 0 a b hf hx, barFaceZero_gen]
  simp only [map_sub, map_neg, map_zsmul, ← sub_eq_add_neg, rawRightTail_apply]
  rfl

private theorem raw_d_wordTwo_even_first (a b c : C.Obj) {qf j qg h qx : ℤ}
    {f : (C.Hom b a).V} {g : (C.Hom c b).V} {x : (C.Hom a c).V}
    (hf : f ∈ (C.Hom b a).deg 0 qf) (hg : g ∈ (C.Hom c b).deg j qg)
    (hx : x ∈ (C.Hom a c).deg h qx) (hdf : (C.Hom b a).d f = 0)
    (hdg : (C.Hom c b).d g = 0) (hdx : (C.Hom a c).d x = 0) :
    (rawComplex Δ).d (wordTwo a b c f g x) =
      wordOne a c (C.compL c b a f g) x - wordOne a b f (C.compL a c b g x) -
        wordOne b c g (C.compL b a c x f) := by
  let t := barGen C ((Bimodule.diagonal C).left a).obj b c g x
  have ht : t ∈ (barT ((Bimodule.diagonal C).left a) 1 b).deg (j - 1 + h) (qg + qx) :=
    barGen_mem ((Bimodule.diagonal C).left a).obj b c
      (h₁ := j - 1) (by simpa only [sub_add_cancel] using hg) hx rfl rfl
  have hdt : (barT ((Bimodule.diagonal C).left a) 1 b).d t = 0 := by
    change (barStep C ((Bimodule.diagonal C).left a).obj b).d t = _
    erw [barStep_d_gen, hdg, hdx]
    simp only [barGen, map_zero, LinearMap.zero_apply, neg_zero, sub_zero]
  have hsgn : (C.Hom b a).sgn f = f := by
    simpa using (C.Hom b a).sgn_deg 0 qf f hf
  change (rawInternalComplex Δ).d (GComplex.sumIncl _ 2 (rawGen Δ 1 a b f t)) +
    rawBoundary Δ (GComplex.sumIncl _ 2 (rawGen Δ 1 a b f t)) = _
  rw [GComplex.sum_d_incl, rawGen_d, hdf, hdt, rawGen_zero_left, rawGen_zero_right,
    neg_zero, sub_zero, map_zero, zero_add, rawBoundary_incl_succ]
  change GComplex.sumIncl _ 1
    (rawNoncyclic Δ 1 (rawGen Δ 1 a b f t) + rawCyclic Δ 1 (rawGen Δ 1 a b f t)) = _
  erw [rawNoncyclic_gen, rawCyclic_gen, rawRotate_tmul Δ 1 a b hf ht, rawRightTail_gen]
  have hface : barFace ((Bimodule.diagonal C).left a) 1 a
      (barGen C (barT ((Bimodule.diagonal C).left a) 1) a b f t) =
      barGen C ((Bimodule.diagonal C).left a).obj a c (C.compL c b a f g) x -
        barGen C ((Bimodule.diagonal C).left a).obj a b f (C.compL a c b g x) := by
    let L := (Bimodule.diagonal C).left a
    change barFaceStep C L.obj (barFaceZero L) a
      (barGen C (barStep C L.obj) a b f (barGen C L.obj b c g x)) = _
    erw [barFaceStep_gen, barMulL_gen, barFaceZero_gen, hsgn]
    rfl
  have htail : rawRightTail Δ b a 0 c x f = C.compL b a c x f := rfl
  rw [hface, htail]
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, map_neg, map_add,
    sub_eq_add_neg, wordOne, rawGen]
  rfl

/-- The length-zero chain of the diagonal identity. -/
def rawIdentity (a : C.Obj) : RawChains Δ :=
  wordZero a (C.id a)

private theorem rawIdentity_closed (a : C.Obj) : (rawComplex Δ).d (rawIdentity a) = 0 := by
  rw [rawIdentity, raw_d_wordZero, C.id_closed, map_zero]

private def rawIdentityClass (a : C.Obj) : (rawComplex Δ).H :=
  (rawComplex Δ).cls (rawIdentity a) (rawIdentity_closed a)

/-- The Hochschild class of the identity in the normalized cyclic complex (F l.2595). -/
def identityClass (a : C.Obj) : (complex Δ).H :=
  (normalizeChainHom Δ).mapH (rawIdentityClass a)

/-- The graded block data of a cone with underlying graded sum `Y ⊕ X[1]`.
`X₁` denotes the shifted source, and `δ : X₁ → Y` has degree one.
The differential on inclusion and projection is the off-diagonal cone differential.
The four maps are allowed to be nonclosed. -/
structure ConeBlocks (X₁ Y K : C.Obj) where
  /-- Graded inclusion of the shifted source block. -/
  inclX : (C.Hom X₁ K).V
  /-- Graded inclusion of the target block. -/
  inclY : (C.Hom Y K).V
  /-- Graded projection onto the shifted source block. -/
  projX : (C.Hom K X₁).V
  /-- Graded projection onto the target block. -/
  projY : (C.Hom K Y).V
  /-- Closed degree-one arrow from the shifted source into the target block. -/
  arrow : (C.Hom X₁ Y).V
  inclX_deg : inclX ∈ (C.Hom X₁ K).deg 0 0
  inclY_deg : inclY ∈ (C.Hom Y K).deg 0 0
  projX_deg : projX ∈ (C.Hom K X₁).deg 0 0
  projY_deg : projY ∈ (C.Hom K Y).deg 0 0
  arrow_deg : arrow ∈ (C.Hom X₁ Y).deg 1 0
  d_inclX : (C.Hom X₁ K).d inclX = C.compL X₁ Y K inclY arrow
  d_inclY : (C.Hom Y K).d inclY = 0
  d_projX : (C.Hom K X₁).d projX = 0
  d_projY : (C.Hom K Y).d projY = -C.compL K X₁ Y arrow projX
  d_arrow : (C.Hom X₁ Y).d arrow = 0
  projX_inclX : C.compL X₁ K X₁ projX inclX = C.id X₁
  projY_inclY : C.compL Y K Y projY inclY = C.id Y
  projX_inclY : C.compL Y K X₁ projX inclY = 0
  split : C.compL K X₁ K inclX projX + C.compL K Y K inclY projY = C.id K

variable {X₁ Y K : C.Obj}

/-- The chain primitive of the cone identity has two length-one terms and one
length-two term. The last term retains the twisting arrow. -/
def ConeBlocks.primitive (B : ConeBlocks X₁ Y K) : RawChains Δ :=
  wordOne K X₁ B.inclX B.projX + wordOne K Y B.inclY B.projY +
    wordTwo K Y X₁ B.inclY B.arrow B.projX

/-- At the chain level the off-diagonal terms cancel between lengths one and two
(F l.2596–2600). -/
theorem ConeBlocks.primitive_spec (B : ConeBlocks X₁ Y K) :
    (rawComplex Δ).d B.primitive =
      rawIdentity K - (rawIdentity X₁ + rawIdentity Y) := by
  rw [ConeBlocks.primitive, map_add, map_add,
    raw_d_wordOne K X₁ B.inclX_deg B.projX_deg, raw_d_wordOne K Y B.inclY_deg B.projY_deg,
    raw_d_wordTwo_even_first K Y X₁ B.inclY_deg B.arrow_deg B.projX_deg
      B.d_inclY B.d_arrow B.d_projX, B.projX_inclY]
  have hy : (C.Hom Y K).sgn B.inclY = B.inclY := by
    simpa using (C.Hom Y K).sgn_deg 0 0 B.inclY B.inclY_deg
  simp only [B.d_inclX, B.d_inclY, B.d_projX, B.d_projY, hy,
    B.projX_inclX, B.projY_inclY, wordOne_zero_left, wordOne_zero_right, wordOne_neg,
    neg_neg, neg_zero, sub_zero, zero_sub, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  have hs : wordZero K (C.compL K X₁ K B.inclX B.projX) +
      wordZero K (C.compL K Y K B.inclY B.projY) = rawIdentity K :=
    (map_add _ _ _).symm.trans (congrArg (wordZero K) B.split)
  rw [← hs]
  unfold rawIdentity
  abel

private theorem rawIdentityClass_sub_add (x y z : C.Obj) (w : RawChains Δ)
    (hw : (rawComplex Δ).d w = rawIdentity x - (rawIdentity y + rawIdentity z)) :
    rawIdentityClass x = rawIdentityClass y + rawIdentityClass z := by
  let A := rawComplex Δ
  have hclosed : A.d (rawIdentity x - (rawIdentity y + rawIdentity z)) = 0 := by
    rw [← hw]
    exact A.d_d w
  apply sub_eq_zero.mp
  change Submodule.Quotient.mk (⟨rawIdentity x, rawIdentity_closed x⟩ : A.cocycles) -
    (Submodule.Quotient.mk (⟨rawIdentity y, rawIdentity_closed y⟩ : A.cocycles) +
      Submodule.Quotient.mk (⟨rawIdentity z, rawIdentity_closed z⟩ : A.cocycles)) = 0
  rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub]
  exact (A.cls_eq_zero_iff_exists _ hclosed).2 ⟨w, hw⟩

/-- Identity additivity in the normalized Hochschild complex (F l.2595–2600). -/
theorem ConeBlocks.identityClass_eq (B : ConeBlocks X₁ Y K) :
    identityClass K = identityClass X₁ + identityClass Y := by
  simp only [identityClass, ← map_add, rawIdentityClass_sub_add K X₁ Y B.primitive B.primitive_spec]

/-- Closed mutually inverse homogeneous maps carry the homological shift sign.
The quantum degrees of the two maps can be arbitrary opposites (F l.2600–2601). -/
theorem identityClass_shift {a b : C.Obj} {h q : ℤ}
    {f : (C.Hom a b).V} {g : (C.Hom b a).V}
    (hf : f ∈ (C.Hom a b).deg h q) (hg : g ∈ (C.Hom b a).deg (-h) (-q))
    (hdf : (C.Hom a b).d f = 0) (hdg : (C.Hom b a).d g = 0)
    (hfg : C.compL b a b f g = C.id b) (hgf : C.compL a b a g f = C.id a) :
    identityClass b = (Int.negOnePow h : ℤ) • identityClass a := by
  let A := rawComplex Δ
  have hw : A.d (wordOne b a f g) = rawIdentity b - (Int.negOnePow h : ℤ) • rawIdentity a := by
    rw [raw_d_wordOne b a hf hg, hdf, hdg, wordOne_zero_left, wordOne_zero_right, neg_zero,
      sub_zero, zero_add, hfg, hgf, mul_neg, Int.negOnePow_neg, Int.negOnePow_mul_self]
    rfl
  have hclosed : A.d (rawIdentity b - (Int.negOnePow h : ℤ) • rawIdentity a) = 0 := by
    rw [← hw]
    exact A.d_d _
  have he : rawIdentityClass b = (Int.negOnePow h : ℤ) • rawIdentityClass a := by
    apply sub_eq_zero.mp
    let p := A.coboundaries.comap A.cocycles.subtype
    change p.mkQ ⟨rawIdentity b, rawIdentity_closed b⟩ -
      (Int.negOnePow h : ℤ) • p.mkQ ⟨rawIdentity a, rawIdentity_closed a⟩ = 0
    rw [← map_zsmul, ← map_sub]
    exact (A.cls_eq_zero_iff_exists _ hclosed).2 ⟨_, hw⟩
  simp only [identityClass, he, map_zsmul]

/-- Trace additivity for the cone of an arrow with its source displayed before shifting.
A chain map out of the normalized cyclic complex carries this equation to the
coefficient complex of a chosen exterior (F l.2587–2601). -/
theorem ConeBlocks.identityClass_triangle (B : ConeBlocks X₁ Y K) {X : C.Obj}
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X) :
    identityClass K = identityClass Y - identityClass X := by
  rw [B.identityClass_eq, identityClass_shift (h := -1) hf hg hdf hdg hfg hgf]
  simp only [Int.reduceNeg, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, sub_eq_add_neg]
  abel

section Exterior

variable {D : DGCat k} {Q : Bimodule D D} {F : DGFunctor C D}
  (J : @Bimodule.Hom k _ C C (Bimodule.diagonal C)
    (Bimodule.restrictTarget (Bimodule.restrictSource Q F) F))

include J

private def exteriorWordOne (a b : C.Obj) (f : (C.Hom b a).V) (x : (C.Hom a b).V) :
    RawChains Q :=
  GComplex.sumIncl (rawLayerComplex Q) 1
    (rawGen Q 0 (F.obj a) (F.obj b) ((F.map b a).f f)
      ((Bimodule.Hom.app J a b).f x))

private def exteriorWordTwo (a b c : C.Obj) (f : (C.Hom b a).V) (g : (C.Hom c b).V)
    (x : (C.Hom a c).V) : RawChains Q :=
  GComplex.sumIncl (rawLayerComplex Q) 2
    (rawGen Q 1 (F.obj a) (F.obj b) ((F.map b a).f f)
      (barGen D (Q.left (F.obj a)).obj (F.obj b) (F.obj c) ((F.map c b).f g)
        ((Bimodule.Hom.app J a c).f x)))

private theorem push_wordOne (a b : C.Obj) (f : (C.Hom b a).V) (x : (C.Hom a b).V) :
    (pushRaw J).f (wordOne a b f x) = exteriorWordOne J a b f x := by
  change (pushRawInternal J).f _ = _
  rw [wordOne, pushRawInternal_incl, pushRawLayer_gen]
  rfl

private theorem push_wordTwo (a b c : C.Obj) (f : (C.Hom b a).V) (g : (C.Hom c b).V)
    (x : (C.Hom a c).V) :
    (pushRaw J).f (wordTwo a b c f g x) = exteriorWordTwo J a b c f g x := by
  change (pushRawInternal J).f _ = _
  rw [wordTwo, pushRawInternal_incl, pushRawLayer_gen]
  unfold exteriorWordTwo
  exact congrArg (fun y => GComplex.sumIncl (rawLayerComplex Q) 2
    (rawGen Q 1 (F.obj a) (F.obj b) ((F.map b a).f f) y))
    (F.pushBarT_gen (pushLeft J a) 0 b c g x)

/-- The cone primitive in a chosen cyclic coefficient. The two block terms
retain their placed factors, and the length-two term retains the image of the
actual cone arrow (F l.2587–2601). -/
def ConeBlocks.exteriorPrimitive (B : ConeBlocks X₁ Y K) : (complex Q).V :=
  normalize Q (exteriorWordOne J K X₁ B.inclX B.projX + exteriorWordOne J K Y B.inclY B.projY +
    exteriorWordTwo J K Y X₁ B.inclY B.arrow B.projX)

/-- The signed cyclic pushforward computes the displayed exterior primitive
term by term across all of its bar lengths (F l.2591–2600). -/
theorem ConeBlocks.push_primitive (B : ConeBlocks X₁ Y K) :
    (pushHom J).f (normalize Δ B.primitive) = B.exteriorPrimitive J := by
  change pushNormalized J (normalize Δ B.primitive) = _
  refine (pushNormalized_normalize J _).trans (congrArg (normalize Q) ?_)
  rw [ConeBlocks.primitive, map_add (pushRaw J).f, map_add (pushRaw J).f,
    push_wordOne, push_wordOne, push_wordTwo]

omit J in
private theorem normalize_wordZero (a : C.Obj) (x : (C.Hom a a).V) :
    normalize Δ (wordZero a x) = insertZero Δ a x := by
  exact (normalize_incl Δ 0 _).trans
    ((congrArg (GComplex.sumIncl (layerComplex Δ) 0) (normalizeLayer_incl Δ 0 a x)).trans
      (insertZero_eq_sumIncl Δ a x).symm)

/-- Boundary in the actual normalized trace with the retained exterior
coefficient. In particular the inserted identity is the length-zero value of
the specified coefficient map, and the primitive need not vanish at positive
bar length (F l.2591–2600). -/
theorem ConeBlocks.exteriorPrimitive_spec (B : ConeBlocks X₁ Y K) :
    (complex Q).d (B.exteriorPrimitive J) =
      insertZero Q (F.obj K) ((J.app K K).f (C.id K)) -
        (insertZero Q (F.obj X₁) ((J.app X₁ X₁).f (C.id X₁)) +
         insertZero Q (F.obj Y) ((J.app Y Y).f (C.id Y))) := by
  rw [← B.push_primitive J, ← (pushHom J).comm_apply]
  change (pushHom J).f ((complex Δ).d ((normalizeChainHom Δ).f B.primitive)) = _
  rw [← (normalizeChainHom Δ).comm_apply, B.primitive_spec]
  change (pushHom J).f (normalize Δ (rawIdentity K - (rawIdentity X₁ + rawIdentity Y))) = _
  simp only [map_sub, map_add, rawIdentity, normalize_wordZero, pushHom_insertZero]

/-- Insertion sends the disk identity to the class of its actual diagonal
coefficient in the chosen exterior (F l.2591–2595). -/
theorem push_identityClass (a : C.Obj) :
    let x := (J.app a a).f (C.id a)
    (pushHom J).mapH (identityClass a) =
      (complex Q).cls (insertZero Q (F.obj a) x)
        ((complex_d_insertZero Q (F.obj a) x).trans
          ((congrArg (insertZero Q (F.obj a)) ((J.app a a).map_closed (C.id_closed a))).trans
            (map_zero _))) := by
  rw [identityClass, rawIdentityClass, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ <|
    (congrArg (pushHom J).f (normalize_wordZero a (C.id a))).trans
      (pushHom_insertZero J a (C.id a))

/-- Cone additivity after insertion into the normalized cyclic exterior
(F l.2587–2601). Both diagonal terms use the same exterior coefficient. -/
theorem ConeBlocks.exterior_identity_triangle (B : ConeBlocks X₁ Y K) {X : C.Obj}
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X) :
    (pushHom J).mapH (identityClass K) =
      (pushHom J).mapH (identityClass Y) - (pushHom J).mapH (identityClass X) := by
  exact (congrArg (pushHom J).mapH (B.identityClass_triangle hf hg hdf hdg hfg hgf)).trans
    (map_sub (pushHom J).mapH _ _)

end Exterior

section MovingWire

variable {S Q : C.Obj}

/-- The named arrows in the common residue disk of X l.4430–4433. Here `Q` is
the cone of the dot, `incl` and `proj` read its first summand, and `other` reads
its second summand with the degree shift. The dots act on the straight strand
and the first cone summand respectively. -/
structure ResidueBead (S Q : C.Obj) where
  /-- Graded inclusion of the straight strand as the first cone summand. -/
  incl : (C.Hom S Q).V
  /-- Graded projection onto the straight strand from the first cone summand. -/
  proj : (C.Hom Q S).V
  /-- Graded inclusion into the other cone summand, with its shift recorded below. -/
  other : (C.Hom S Q).V
  /-- The dot on the straight strand. -/
  dot : (C.Hom S S).V
  /-- The dot on the first summand of the residue cone. -/
  cornerDot : (C.Hom Q Q).V
  incl_deg : incl ∈ (C.Hom S Q).deg 0 0
  proj_deg : proj ∈ (C.Hom Q S).deg 0 0
  other_deg : other ∈ (C.Hom S Q).deg 1 (-2)
  dot_deg : dot ∈ (C.Hom S S).deg 0 2
  cornerDot_deg : cornerDot ∈ (C.Hom Q Q).deg 0 2
  d_incl : (C.Hom S Q).d incl = C.compL S S Q other dot
  d_proj : (C.Hom Q S).d proj = 0
  d_other : (C.Hom S Q).d other = 0
  d_dot : (C.Hom S S).d dot = 0
  d_cornerDot : (C.Hom Q Q).d cornerDot = 0
  proj_incl : C.compL S Q S proj incl = C.id S
  proj_other : C.compL S Q S proj other = 0
  cornerDot_other : C.compL S Q Q cornerDot other = 0
  dot_proj : C.compL Q S S dot proj = C.compL Q Q S proj cornerDot

variable (B : ResidueBead S Q)

/-- The bead cycle in the raw trace, using the suspended bar slots before the
cyclic coefficient. With coefficient-first words it is `e[] - l[Xe]`
(X l.4413–4425, 4430–4433). -/
def ResidueBead.rawCycle : RawChains Δ :=
  wordZero Q (C.compL Q S Q B.incl B.proj) +
    wordOne Q Q B.cornerDot (C.compL Q S Q B.other B.proj)

/-- A primitive relating the bead cycle to the straight identity. The
length-two terms keep the two placements of the dot distinct
(X l.4430–4433). -/
def ResidueBead.rawPrimitive : RawChains Δ :=
  -wordOne S Q B.proj B.incl + wordTwo S S Q B.dot B.proj B.other -
    wordTwo S Q Q B.proj B.cornerDot B.other

/-- The internal term from the nonclosed inclusion is canceled by the
length-two faces in the actual cyclic dg bar (X l.4430–4433). -/
theorem ResidueBead.rawPrimitive_spec :
    (rawComplex Δ).d B.rawPrimitive = B.rawCycle - rawIdentity S := by
  rw [ResidueBead.rawPrimitive, map_sub, map_add, map_neg,
    raw_d_wordOne S Q B.proj_deg B.incl_deg,
    raw_d_wordTwo_even_first S S Q B.dot_deg B.proj_deg B.other_deg B.d_dot B.d_proj B.d_other,
    raw_d_wordTwo_even_first S Q Q B.proj_deg B.cornerDot_deg B.other_deg
      B.d_proj B.d_cornerDot B.d_other]
  simp only [B.d_proj, B.d_incl, B.proj_incl, B.proj_other, B.cornerDot_other, B.dot_proj,
    wordOne_zero_left, wordOne_zero_right, zero_mul, Int.negOnePow_zero, Units.val_one,
    one_smul, neg_zero, add_zero, zero_add, ResidueBead.rawCycle, rawIdentity,
    GComplex.sgn_deg _ _ _ _ B.proj_deg, sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

/-- Sewing with the enriched coefficient carries the bead cycle to the
straight identity up to the displayed primitive. The map is the normalized
trace pushforward, so both chamber actions and the cyclic sign are retained
(F l.263–266, 430–438; X l.4430–4433). -/
theorem ResidueBead.sew_boundary {D : DGCat k} {P : Bimodule D D} {F : DGFunctor C D}
    (J : Bimodule.Hom Δ ((P.restrictSource F).restrictTarget F)) :
    (complex P).d ((pushHom J).f (normalize Δ B.rawPrimitive)) =
      (show Chains P from (pushHom J).f (normalize Δ B.rawCycle)) -
        insertZero P (F.obj S) ((J.app S S).f (C.id S)) := by
  rw [← (pushHom J).comm_apply]
  change (pushHom J).f ((complex Δ).d ((normalizeChainHom Δ).f B.rawPrimitive)) = _
  rw [← (normalizeChainHom Δ).comm_apply, B.rawPrimitive_spec]
  change (pushHom J).f (normalize Δ (B.rawCycle - rawIdentity S)) = _
  simp only [map_sub, rawIdentity, normalize_wordZero, pushHom_insertZero]

/-- The sewn bead and the actual core identity differ by a boundary whenever
the seam comparison takes the straight insertion to the marked cylinder
(F l.264–265; X l.4430–4435). -/
theorem ResidueBead.sew_core_boundary {D E : DGCat k} {P : Bimodule D D}
    {F : DGFunctor C D} {v : E.Obj}
    (J : Bimodule.Hom Δ ((P.restrictSource F).restrictTarget F))
    (close : GComplex.Hom (complex P) (E.Hom v v))
    (mark : close.f (insertZero P (F.obj S) ((J.app S S).f (C.id S))) = E.id v) :
    (E.Hom v v).d (close.f ((pushHom J).f (normalize Δ B.rawPrimitive))) =
      close.f ((pushHom J).f (normalize Δ B.rawCycle)) - E.id v := by
  rw [← close.comm_apply, B.sew_boundary J, map_sub, mark]

end MovingWire

end ExoticS4.Strict.Trace

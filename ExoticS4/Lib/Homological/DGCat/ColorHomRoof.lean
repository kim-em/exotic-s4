module

public import ExoticS4.Lib.Homological.DGCat.MarkedTranslation

/-! # The Hom roof for the common list of colors (F l.2127–2142, X l.7997–8001)

The objects selected by a pure-color inclusion can move in the common list.
The inverse leg below is inverted on cohomology. On complexes use its roof.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C D U V : DGCat k}

/-- The pure-color inclusion on the marked objects, with the actual
dual-number action on the target Hom corners (F l.2127–2142).
The objects in the ambient dg category need not be constant lifts. -/
structure ColorHomMarking (C U : DGCat k) where
  /-- Include the indicated shade of every marked object and Hom. -/
  incl : DGFunctor C.dualNumbers U
  hom_equiv : incl.IsQuasiFullyFaithful
  /-- Multiplication by the parameter on ambient Homs between marked objects. -/
  eta : ∀ a b, GComplex.Hom (U.Hom (incl.obj a) (incl.obj b)).etaShift
    (U.Hom (incl.obj a) (incl.obj b))
  square_zero : ∀ a b x, (eta a b).f ((eta a b).f x) = 0
  scalar_left : ∀ a b c x y, (eta a c).f (U.compL _ _ _ y x) =
    U.compL _ _ _ ((eta b c).f y) x
  scalar_right : ∀ a b c x y, (eta a c).f (U.compL _ _ _ y x) =
    U.compL _ _ _ y ((eta a b).f x)
  linear_eta : ∀ a b (x : (C.Hom a b).dualNumbers.V),
    (incl.map a b).f (0, x.1) = (eta a b).f ((incl.map a b).f x)

namespace ColorHomMarking

variable (I : ColorHomMarking C U) (J : ColorHomMarking D V)

/-- Cohomology coordinates on a translated Hom at the common list
(F l.2132–2142). The dg roof uses the forward inclusion itself. -/
noncomputable def coord (a b : C.Obj) :=
  LinearEquiv.ofBijective (I.incl.map a b).mapH (I.hom_equiv a b)

/-- The right leg of the Hom roof for the translated arrow; the left
leg is the source inclusion on the same Hom (X l.7997–8001). -/
def forward (F : DGFunctor C D) := F.dualNumbers.comp J.incl

/-- The map on all Hom classes, with the inverse leg taken only after
passing to cohomology (X l.7739–7745, 7997–8001). -/
noncomputable def arrow (F : DGFunctor C D) (a b : C.Obj) :=
  ((J.forward F).map a b).mapH ∘ₗ (I.coord a b).symm.toLinearMap

/-- The roof is marked over its pure-color leg (X l.7997–8001). -/
theorem arrow_image (F : DGFunctor C D) (a b : C.Obj) (x : (C.Hom a b).dualNumbers.H) :
    I.arrow J F a b ((I.incl.map a b).mapH x) = ((J.forward F).map a b).mapH x :=
  congrArg ((J.forward F).map a b).mapH ((I.coord a b).symm_apply_apply x)

/-- Removing the output marking gives the extension of the ordinary
map on the input coordinates (X l.7997–8001). -/
theorem coord_arrow (F : DGFunctor C D) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    (J.coord _ _).symm (I.arrow J F a b x) =
      (F.dualNumbers.map a b).mapH ((I.coord a b).symm x) :=
  (congrArg (J.coord _ _).symm (Hom.mapH_comp (J.incl.map _ _) (F.dualNumbers.map a b) _)).trans
    ((J.coord _ _).symm_apply_apply _)

/-- The intermediate marking cancels when composing the translated
arrows of (13.1) (X l.7997–8001). -/
theorem arrow_follow {E W : DGCat k} (K : ColorHomMarking E W)
    (F : DGFunctor C D) (G : DGFunctor D E) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    J.arrow K G _ _ (I.arrow J F a b x) = I.arrow K (F.comp G) a b x :=
  let y := (I.coord a b).symm x
  have comp : ((G.dualNumbers.map _ _).comp (F.dualNumbers.map a b)).mapH y =
      ((F.comp G).dualNumbers.map a b).mapH y := Hom.mapH_congr (fun _ => rfl) y
  (K.coord _ _).symm.injective ((J.coord_arrow K G _ _ _).trans
    ((congrArg (G.dualNumbers.map _ _).mapH (I.coord_arrow J F a b x)).trans
      ((Hom.mapH_comp _ _ y).symm.trans (comp.trans (I.coord_arrow K (F.comp G) a b x).symm))))


/-- The derived reduction roof uses the same pure-color model on every
corner; its cohomological map is the first coordinate (X l.7739–7745).
The row contraction is `GComplex.coefficient_contraction`. -/
noncomputable def reduction (a b : C.Obj) :=
  (C.dualNumbersReduce.map a b).mapH ∘ₗ (I.coord a b).symm.toLinearMap

/-- Composition, hence either incident collar action, on arbitrary
translated Hom classes. No chain inverse to a color inclusion is used
(F l.2136–2142, X l.7997–8001). -/
theorem arrow_comp (F : DGFunctor C D) (a b c : C.Obj)
    (g : (U.Hom (I.incl.obj b) (I.incl.obj c)).H)
    (f : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    I.arrow J F a c ((U.comp _ _ _).mapH₂ g f) =
      (V.comp _ _ _).mapH₂ (I.arrow J F b c g) (I.arrow J F a b f) :=
  match (I.hom_equiv b c).2 g, (I.hom_equiv a b).2 f with
  | ⟨y, hy⟩, ⟨x, hx⟩ => hy ▸ hx ▸
    ((congrArg (I.arrow J F a c) (I.incl.mapH_compL a b c y x).symm).trans
      ((I.arrow_image J F a c _).trans (((J.forward F).mapH_compL a b c y x).trans
        (congrArg₂ (fun v u => (V.comp _ _ _).mapH₂ v u)
          (I.arrow_image J F b c y).symm (I.arrow_image J F a b x).symm))))

/-- The marked reduction commutes with the unprojected arrow on every
Hom class (X l.7997–8001). -/
theorem reduction_arrow (F : DGFunctor C D) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    J.reduction (F.obj a) (F.obj b) (I.arrow J F a b x) =
      (F.map a b).mapH (I.reduction a b x) :=
  let y := (I.coord a b).symm x
  have proj (t : (C.Hom a b).dualNumbers.H) :
      (D.dualNumbersReduce.map _ _).mapH ((F.dualNumbers.map a b).mapH t) =
        (F.map a b).mapH ((C.dualNumbersReduce.map a b).mapH t) :=
    match exists_cls t with | ⟨_, _, ht⟩ => ht ▸ rfl
  (congrArg (D.dualNumbersReduce.map _ _).mapH (I.coord_arrow J F a b x)).trans (proj y)

/-- The marked lift in the common list at a translated object (X l.8081–8087). -/
noncomputable def liftClass (a : C.Obj) (p : (C.Hom a a).H) :=
  (I.incl.map a a).mapH (constantClass C a p)

/-- The constructed lift reduces to the original class through the marked
coefficient resolution (X l.7739–7745, 8086–8087). -/
theorem reduction_liftClass (a : C.Obj) (p : (C.Hom a a).H) :
    I.reduction a a (I.liftClass a p) = p :=
  (congrArg (C.dualNumbersReduce.map a a).mapH
    ((I.coord a a).symm_apply_apply (constantClass C a p))).trans
    (match exists_cls p with | ⟨_, _, h⟩ => h ▸ rfl)

/-- Transporting the ordinary arrow and transporting the sheet give the
same class on the unprojected target (X l.8050–8053, 8086–8087). -/
theorem arrow_liftClass (F : DGFunctor C D) (a : C.Obj) (p : (C.Hom a a).H) :
    I.arrow J F a a (I.liftClass a p) = J.liftClass (F.obj a) ((F.map a a).mapH p) :=
  have eqv : ((F.dualNumbers.map a a).comp (C.dualNumbersIncl.map a a)).mapH p =
      ((D.dualNumbersIncl.map _ _).comp (F.map a a)).mapH p :=
    Hom.mapH_congr (fun x => show ((F.map a a).f x, (F.map a a).f 0) = ((F.map a a).f x, 0) from
      Prod.ext rfl ((F.map a a).f.map_zero)) p
  (I.arrow_image J F a a _).trans
    ((Hom.mapH_comp (J.incl.map _ _) (F.dualNumbers.map a a) _).trans
      (congrArg (J.incl.map _ _).mapH ((Hom.mapH_comp _ _ p).symm.trans
        (eqv.trans (Hom.mapH_comp _ _ p)))))

/-- The centrality of the marked lift on all translated Hom corners
comes from surjectivity on cohomology of the pure-color leg (F l.2136–2142,
X l.8081–8087). -/
theorem liftClass_central (p : ∀ a, (C.Hom a a).H)
    (central : ∀ a b (x : (C.Hom a b).H),
      (C.comp a b b).mapH₂ (p b) x = (C.comp a a b).mapH₂ x (p a))
    (a b : C.Obj) (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    (U.comp _ _ _).mapH₂ (I.liftClass b (p b)) x =
      (U.comp _ _ _).mapH₂ x (I.liftClass a (p a)) :=
  match (I.hom_equiv a b).2 x with
  | ⟨y, hy⟩ => hy ▸ (I.incl.mapH_compL a b b (constantClass C b (p b)) y).symm.trans
      ((congrArg (I.incl.map a b).mapH (constantClass_central p central a b y)).trans
        (I.incl.mapH_compL a a b y (constantClass C a (p a))))

/-- Both actions on the unprojected arrow graph in the common-list roof.
The residual object is any marked target object (X l.7997–8001, 8081–8087). -/
theorem graph_sheet (F : DGFunctor C D) (p : ∀ a, (C.Hom a a).H) (q : ∀ d, (D.Hom d d).H)
    (central : ∀ b d (x : (D.Hom b d).H),
      (D.comp b d d).mapH₂ (q d) x = (D.comp b b d).mapH₂ x (q b))
    (placed : ∀ a, (F.map a a).mapH (p a) = q (F.obj a))
    (a : C.Obj) (d : D.Obj) (x : (V.Hom (J.incl.obj (F.obj a)) (J.incl.obj d)).H) :
    (V.comp _ _ _).mapH₂ (J.liftClass d (q d)) x =
      (V.comp _ _ _).mapH₂ x (I.arrow J F a a (I.liftClass a (p a))) :=
  (J.liftClass_central q central (F.obj a) d x).trans
    (congrArg ((V.comp _ _ _).mapH₂ x) ((I.arrow_liftClass J F a _).trans
      (congrArg (J.liftClass _) (placed a))).symm)

/-- Both legs of the roof are maps of coefficient complexes, including
the periodic η-differential used for derived reduction (X l.7739–7745).
This checks coefficient linearity on the named arrow. -/
theorem forward_eta (F : DGFunctor C D) (a b : C.Obj) (x : (C.Hom a b).dualNumbers.V) :
    ((J.forward F).map a b).f (0, x.1) =
      (J.eta _ _).f (((J.forward F).map a b).f x) :=
  (congrArg (J.incl.map _ _).f (show ((F.map a b).f 0, (F.map a b).f x.1) =
      (0, (F.map a b).f x.1) from Prod.ext (map_zero _) rfl)).trans
    (J.linear_eta _ _ ((F.dualNumbers.map a b).f x))

/-- Idempotence of the central lift in the common list (X l.8081–8087). -/
theorem liftClass_idempotent (a : C.Obj) (p : (C.Hom a a).H) (hp : (C.comp a a a).mapH₂ p p = p) :
    (U.comp _ _ _).mapH₂ (I.liftClass a p) (I.liftClass a p) = I.liftClass a p :=
  (I.incl.mapH_compL a a a _ _).symm.trans
    (congrArg (I.incl.map a a).mapH (constantClass_idempotent C a p hp))

/-- The transported reduction kernel is square-zero, even for two different
Hom corners (X l.8086–8087). -/
theorem reduction_kernel_comp (a b c : C.Obj)
    (g : (U.Hom (I.incl.obj b) (I.incl.obj c)).H)
    (f : (U.Hom (I.incl.obj a) (I.incl.obj b)).H)
    (hg : I.reduction b c g = 0) (hf : I.reduction a b f = 0) :
    (U.comp _ _ _).mapH₂ g f = 0 :=
  let y := (I.coord b c).symm g
  let x := (I.coord a b).symm f
  calc
    _ = (U.comp _ _ _).mapH₂ ((I.incl.map b c).mapH y) ((I.incl.map a b).mapH x) :=
      congrArg₂ (fun v u => (U.comp _ _ _).mapH₂ v u)
        ((I.coord b c).apply_symm_apply g).symm ((I.coord a b).apply_symm_apply f).symm
    _ = _ := (I.incl.mapH_compL a b c y x).symm.trans
      ((congrArg (I.incl.map a c).mapH (Hom.dualNumbers₂_mapH₂_eq_zero (C.comp a b c) hg hf)).trans
        (map_zero _))

/-- Transport of a marked common diagonal through the Hom roofs. The
two maps on the common model are obtained by extending the original
comparison, so the agreement on the marked unit survives (X l.7997–8001). -/
theorem commonDiagonal (F G : DGFunctor C D) (Q : DGFunctor.CommonDiagonal F G)
    (a b : C.Obj) (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    (Q.first.app a b).dualNumbers.mapH
        ((J.coord (F.obj a) (F.obj b)).symm (I.arrow J F a b x)) =
      (Q.second.app a b).dualNumbers.mapH
        ((J.coord (G.obj a) (G.obj b)).symm (I.arrow J G a b x)) :=
  let y := (I.coord a b).symm x
  have common : ((Q.first.app a b).dualNumbers.comp (F.dualNumbers.map a b)).mapH y =
      ((Q.second.app a b).dualNumbers.comp (G.dualNumbers.map a b)).mapH y :=
    Hom.mapH_congr (fun (z : (C.Hom a b).dualNumbers.V) => Prod.ext
      ((Q.first_comm a b z.1).trans (Q.second_comm a b z.1).symm)
      ((Q.first_comm a b z.2).trans (Q.second_comm a b z.2).symm)) y
  (congrArg (Q.first.app a b).dualNumbers.mapH (I.coord_arrow J F a b x)).trans
    ((Hom.mapH_comp _ _ y).symm.trans (common.trans ((Hom.mapH_comp _ _ y).trans
      (congrArg (Q.second.app a b).dualNumbers.mapH (I.coord_arrow J G a b x).symm))))

end ColorHomMarking
end ExoticS4.DGCat

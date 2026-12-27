/- Compatibility of the geometric bracket condition for an arbitrary
isomorphism of smooth cubics with pullback of both equations. -/
module
public import NcCubic.PolarMovingGraph
public import NcCubic.PolarMovingChart
public import NcCubic.PaperFamilyNaturality

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL MvPolynomial JacobiEquations
open SchemeAut (over chartι chartι_transport Restriction transport)
open RelativePGL.LinearChange (Pushes)
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    (F G : Equation (n+1) A) (e : A →+* B) (φ : over F ≅ over G)

/-- Pullback on a literal choice of the two base-changed equations. -/
abbrev baseIso : over (F.base e) ≅ over (G.base e) :=
  change F G (F.base e) (G.base e) e rfl rfl φ

theorem chart_base (i : Fin (n+1)) :
    chartι (F.base e) i ≫ transport F (F.base e) e rfl =
      Spec.map (ofHom (F.baseChart e i)) ≫ chartι F i :=
  chartι_transport F _ e rfl i

theorem graph_base (i j : Fin (n+1)) (s : (F.base e).Chart i →+* R)
    (t : (G.base e).Chart j →+* R)
    (h : Spec.map (ofHom s) ≫ chartι (F.base e) i ≫ (baseIso F G e φ).hom.left =
      Spec.map (ofHom t) ≫ chartι (G.base e) j) :
    Spec.map (ofHom (s.comp (F.baseChart e i))) ≫ chartι F i ≫ φ.hom.left =
      Spec.map (ofHom (t.comp (G.baseChart e j))) ≫ chartι G j := by
  have he := congrArg (· ≫ transport G (G.base e) e rfl) h
  rw [Category.assoc,Category.assoc (chartι (F.base e) i),baseIso,change_transport,
    ← Category.assoc (chartι (F.base e) i),chart_base,
    Category.assoc (Spec.map (ofHom t)),chart_base] at he
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,← Category.assoc (Spec.map (ofHom (F.baseChart e i))),
    Category.assoc (Spec.map (ofHom t))]
  exact he

variable [Algebra ℂ A] [Algebra ℂ B]

def restrictBase (P : Exterior (n+1) A) (i : Fin (n+1)) (s : (F.base e).Chart i →+* R)
    (D : Restriction (((F.base e).bivector (tensorBase e P)).bracket i) s) :
    Restriction ((F.bivector P).bracket i) (s.comp (F.baseChart e i)) where
  op := D.op
  skew := D.skew
  add := D.add
  leibniz := D.leibniz
  rel a z := by rw [RingHom.comp_apply,Equation.baseChart_chart,map_C,D.rel]
  restrict x y := (D.restrict _ _).trans (congrArg s (F.values_base e P i x y).symm)

theorem pushes_base (P Q : Exterior (n+1) A)
    (h : Pushes F G φ (F.bivector P) (G.bivector Q)) :
    Pushes (F.base e) (G.base e) (baseIso F G e φ)
      ((F.base e).bivector (tensorBase e P)) ((G.base e).bivector (tensorBase e Q)) := by
  intro i j R _ s t he D x y
  apply LinearChange.entries D _ t (chart_constant _ _ i j s t _ he) _ x y
  intro k l
  have ht := h i j _ _ (graph_base F G e φ i j s t he)
    (restrictBase F e P i s D) (G.chart j (X k)) (G.chart j (X l))
  have hu := G.values_base e Q j (G.chart j (X k)) (G.chart j (X l))
  have hh := ht.trans (congrArg t hu)
  simp only [RingHom.comp_apply,Equation.baseChart_chart,map_X] at hh
  exact hh

def PairIso.base {X Y : Representative (n+1) A} (u : PairIso X Y) (f : A →ₐ[ℂ] B) :
    PairIso (X.base f.toRingHom) (Y.base f.toRingHom) :=
  ⟨baseIso X.equation Y.equation f.toRingHom u.val,
    pushes_base _ _ f.toRingHom _ X.tensor Y.tensor u.property⟩

variable {X Y : Representative (n+1) A}

theorem PairIso.base_val (u : PairIso X Y) (f : A →ₐ[ℂ] B) :
    (u.base f).val = baseIso X.equation Y.equation f.toRingHom u.val := rfl

def PairArrows.base (m : PairArrows X Y) (f : A →ₐ[ℂ] B) :
    PairArrows (X.base f.toRingHom) (Y.base f.toRingHom) := by
  refine ⟨Point.base f m.val,?_⟩
  obtain ⟨g,hg,hs⟩ := realize_spec m
  obtain ⟨hc,he⟩ := hs.change (X.equation.base f.toRingHom)
    (Y.equation.base f.toRingHom) f.toRingHom rfl rfl
  refine ⟨_,?_,hc,?_⟩
  · rw [← hg,Point.base_change]
  · have hu := ((realize m).base f).property
    rw [PairIso.base_val,baseIso,← he] at hu
    exact hu

theorem realize_base (hN : 2 ≤ n+1) (m : PairArrows X Y) (f : A →ₐ[ℂ] B) :
    realize (m.base f) = (realize m).base f := by
  obtain ⟨g,hg,hs⟩ := realize_spec m
  apply (realize_iff hN _ _ (hs.change _ _ f.toRingHom rfl rfl)).mpr
  change Point.base f m.val = _
  rw [← hg,Point.base_change]

end NcCubic.Paper.Moving

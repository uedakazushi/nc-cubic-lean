/- Comparison with the strict pullback of a cospan. The needed
hypothesis on one leg is lifting of vertical isomorphisms. -/
module
public import NcCubic.PolarRelativeMap
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.FibrewiseEquivalence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {W X Y Z : BasedCategory.{1,1} C}

def Lifts (q : X ⥤ᵇ Z) : Prop :=
  ∀ {T : C} {x : X.obj} {z : Z.obj} (a : q.obj x ⟶ z),
    Z.p.IsHomLift (𝟙 T) a →
      ∃ (x' : X.obj) (e : q.obj x' = z) (u : x ⟶ x'),
        X.p.IsHomLift (𝟙 T) u ∧ q.map u ≫ eqToHom e = a

structure Strict (f : W ⥤ᵇ X) (p : W ⥤ᵇ Y) (q : X ⥤ᵇ Z) (g : Y ⥤ᵇ Z) : Prop where
  comm (w : W.obj) : q.obj (f.obj w) = g.obj (p.obj w)
  natural {w w' : W.obj} (m : w ⟶ w') :
    q.map (f.map m) ≫ eqToHom (comm w') = eqToHom (comm w) ≫ g.map (p.map m)
  objects (x : X.obj) (y : Y.obj) :
    q.obj x = g.obj y → ∃ w, f.obj w = x ∧ p.obj w = y
  arrows {w w' : W.obj} (a : f.obj w ⟶ f.obj w') (b : p.obj w ⟶ p.obj w') :
    q.map a ≫ eqToHom (comm w') = eqToHom (comm w) ≫ g.map b →
      ∃! m : w ⟶ w', f.map m = a ∧ p.map m = b

namespace Strict
variable {f : W ⥤ᵇ X} {p : W ⥤ᵇ Y} {q : X ⥤ᵇ Z} {g : Y ⥤ᵇ Z}
    (s : Strict f p q g)

def iso : f.toFunctor ⋙ q.toFunctor ≅ p.toFunctor ⋙ g.toFunctor :=
  NatIso.ofComponents (fun w => eqToIso (s.comm w)) (fun m => s.natural m)

theorem vertical (w : W.obj) : Z.p.IsHomLift (𝟙 (W.p.obj w)) (s.iso.hom.app w) :=
  IsHomLift.eqToHom_domain_lift_id (s.comm w)
    ((Functor.congr_obj q.w _).trans (Functor.congr_obj f.w _))

def compare : W ⥤ᵇ product q g where
  toFunctor := TwoFibreProductOver.lift X.p Y.p Z.p q.toFunctor g.toFunctor W.p
    f.toFunctor p.toFunctor f.w p.w s.iso s.vertical
  w := lift_comp_structureFunctor _ _ _ _ _ _ _ _ _ _ _ _

instance : s.compare.toFunctor.Full where
  map_surjective {w w'} m := by
    obtain ⟨a,⟨ha,hb⟩,_⟩ := s.arrows (w := w) (w' := w') m.a m.b m.w
    exact ⟨a,TwoFibreProductOver.Hom.ext' ha hb⟩

instance : s.compare.toFunctor.Faithful where
  map_injective {w w' m m'} e := by
    have ha : f.map m = f.map m' := congrArg
      (fun a => (first q g).map a) e
    have hb : p.map m = p.map m' := congrArg
      (fun a => (second q g).map a) e
    exact (s.arrows (f.map m') (p.map m') (s.natural m')).unique ⟨ha,hb⟩ ⟨rfl,rfl⟩

theorem preimages (hx : X.p.IsFiberedInGroupoids) (hy : Y.p.IsFiberedInGroupoids)
    (hl : Lifts q) : HasVerticalPreimages W.p (product q g).p s.compare.toFunctor := by
  rintro ⟨T,x,y,hx',hy',e,he⟩
  obtain ⟨x',h,u,hu,hu'⟩ := hl e.hom he
  obtain ⟨w,rfl,rfl⟩ := s.objects x' y h
  have hw : W.p.obj w = T := (Functor.congr_obj p.w _).symm.trans hy'
  let P : (product q g).obj := ⟨T,x,p.obj w,hx',hy',e,he⟩
  have hb : Y.p.IsHomLift (𝟙 T) (𝟙 (p.obj w)) := IsHomLift.id hy'
  have hw' : q.map u ≫ eqToHom (s.comm w) = e.hom ≫ g.map (𝟙 _) := by
    rw [g.toFunctor.map_id,Category.comp_id]
    exact hu'
  let m : P ⟶ s.compare.obj w := ⟨𝟙 T ≫ eqToHom hw.symm,u,𝟙 _,
    (IsHomLift.lift_comp_eqToHom_iff X.p _ _ hw.symm).mpr hu,
    (IsHomLift.lift_comp_eqToHom_iff Y.p _ _ hw.symm).mpr hb,hw'⟩
  have hv : (product q g).p.IsHomLift (𝟙 T) m :=
    IsHomLift.of_fac' _ _ _ rfl hw (by change 𝟙 T ≫ eqToHom hw.symm = _; simp)
  have : IsIso m := isIso_of_isHomLift_id hx hy _ hv
  exact ⟨w,hw,asIso m,hv⟩

def equiv (hx : X.p.IsFiberedInGroupoids) (hy : Y.p.IsFiberedInGroupoids)
    (hl : Lifts q) :
    CategoryTheory.Functor.IsEquivalenceOver W.p (product q g).p s.compare.toFunctor :=
  isEquivalenceOver_of_exists_vertical_iso s.compare.w (s.preimages hx hy hl)

end Strict
end NcCubic.Paper.RelativeFibre.Descent

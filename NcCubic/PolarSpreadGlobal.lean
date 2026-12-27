/- The projective action groupoid on smooth cubic equations with
a bivector describes exactly the isomorphisms of the hypersurfaces
transporting all regular-function brackets. Both the construction
and its converse work over arbitrary complex algebras. -/
module
public import NcCubic.PolarSpreadCubic
public import NcCubic.PolarMovingTest

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open CategoryTheory Family RelativePGL
open SchemeAut (over)
open RelativePGL.LinearChange (Pushes)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {X Y : Representative (n+1) A}

theorem Induces.geometric_iff_pushes (hN : 5 ≤ n+1)
    {φ : over X.equation ≅ over Y.equation} {m : Point (n+1) A}
    {g : Change (n+1) A} (h : Induces φ g) (e : Point.change g = m) :
    GeometricArrow m X Y ↔
    Pushes X.equation Y.equation φ
      (X.equation.bivector X.tensor) (Y.equation.bivector Y.tensor) := by
  constructor
  · intro he
    let k : PairArrows X Y := ⟨m,he⟩
    obtain ⟨g',hg',h'⟩ := realize_spec k
    have et : φ = (realize k).val := (h.pgl_iff (by omega) h').mpr (e.trans hg'.symm)
    rw [et]
    exact (realize k).property
  obtain ⟨hc,rfl⟩ := h
  exact fun he => ⟨g,e,hc,he⟩

/-- For the projective coordinates of any given isomorphism, the
action on the representative coincides with transport of brackets. -/
theorem Projects.pushes_iff_arrow (hN : 5 ≤ n+1)
    {φ : over X.equation ≅ over Y.equation} {m : Point (n+1) A} (h : Projects φ m.val) :
    Pushes X.equation Y.equation φ
      (X.equation.bivector X.tensor) (Y.equation.bivector Y.tensor) ↔
    RelativePGL.Arrow m X Y := by
  refine (pushes_iff_local X Y φ).trans (Iff.trans ?_ (arrow_geometric hN m X Y).symm)
  refine forall_congr' fun B => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun f => ?_
  obtain ⟨g,hg,hφ⟩ := h B f.toRingHom
  have he : Point.change g = Point.base f m := Subtype.ext hg
  exact (hφ.geometric_iff_pushes (X := X.base f.toRingHom) (Y := Y.base f.toRingHom) hN he).symm

/-- Geometric realization with the prescribed underlying cubic
isomorphism. -/
def globalRealize (hN : 5 ≤ n+1) (m : GlobalArrows X Y) : PairIso X Y :=
  ⟨(m.isomorphism (by omega)).choose,
    ((m.isomorphism (by omega)).choose_spec.1.pushes_iff_arrow
      (X := X) (Y := Y) hN).mpr m.property⟩

theorem globalRealize_spec (hN : 5 ≤ n+1) (m : GlobalArrows X Y) :
    Projects (globalRealize hN m).val m.val.val :=
  (m.isomorphism (by omega)).choose_spec.1

def globalRecover (hN : 5 ≤ n+1) (u : PairIso X Y) : GlobalArrows X Y :=
  ⟨(projects_global hN u.val).choose,
    ((projects_global hN u.val).choose_spec.1.pushes_iff_arrow
      (X := X) (Y := Y) hN).mp u.property⟩

theorem globalRecover_spec (hN : 5 ≤ n+1) (u : PairIso X Y) :
    Projects u.val (globalRecover hN u).val.val :=
  (projects_global hN u.val).choose_spec.1

theorem globalRecover_realize (hN : 5 ≤ n+1) (m : GlobalArrows X Y) :
    globalRecover hN (globalRealize hN m) = m := by
  apply Subtype.ext
  apply Subtype.ext
  exact (globalRecover_spec hN (globalRealize hN m)).ext (by omega) (globalRealize_spec hN m)

theorem globalRealize_recover (hN : 5 ≤ n+1) (u : PairIso X Y) :
    globalRealize hN (globalRecover hN u) = u := by
  apply Subtype.ext
  exact (globalRealize_spec hN (globalRecover hN u)).unique (by omega) (globalRecover_spec hN u)

/-- All scheme isomorphisms of the represented pairs coincide with
the arrows of the PGL action over the given affine base. -/
def globalEquiv (hN : 5 ≤ n+1) (X Y : Representative (n+1) A) :
    GlobalArrows X Y ≃ PairIso X Y where
  toFun := globalRealize (X := X) (Y := Y) hN
  invFun := globalRecover (X := X) (Y := Y) hN
  left_inv := globalRecover_realize (X := X) (Y := Y) hN
  right_inv := globalRealize_recover (X := X) (Y := Y) hN

variable (hN : 5 ≤ n+1) (X Y : Representative (n+1) A)

theorem globalEquiv_spec (m : GlobalArrows X Y) :
    Projects (globalEquiv hN X Y m).val m.val.val :=
  globalRealize_spec hN m

theorem globalEquiv_symm_spec (u : PairIso X Y) :
    Projects u.val ((globalEquiv hN X Y).symm u).val.val :=
  globalRecover_spec hN u

theorem globalEquiv_iff (m : GlobalArrows X Y) (u : PairIso X Y) :
    globalEquiv hN X Y m = u ↔ Projects u.val m.val.val := by
  refine ⟨fun h => h ▸ globalEquiv_spec hN X Y m,fun h => ?_⟩
  exact Subtype.ext ((globalEquiv_spec hN X Y m).unique (by omega) h)

theorem globalEquiv_local (m : GlobalArrows X Y) [IsLocalRing B] (f : A →ₐ[ℂ] B) :
    ∃ g : Change (n+1) B, Point.change g = Point.base f m.val ∧
      Induces ((globalEquiv hN X Y m).base f).val g := by
  obtain ⟨g,hg,hφ⟩ := globalEquiv_spec hN X Y m B f.toRingHom
  exact ⟨g,Subtype.ext hg,hφ⟩

theorem globalEquiv_forget (m : GlobalArrows X Y) (k : CubicArrows X.equation Y.equation)
    (e : k.val = m.val) :
    globalCubicEquiv hN _ _ k = (globalEquiv hN X Y m).val := by
  apply (globalCubicEquiv_spec hN _ _ k).unique (by omega)
  rw [e]
  exact globalEquiv_spec hN X Y m

theorem globalEquiv_trans (Z : Representative (n+1) A)
    (m : GlobalArrows X Y) (k : GlobalArrows Y Z) (l : GlobalArrows X Z)
    (e : l.val = k.val * m.val) :
    (globalEquiv hN X Z l).val = (globalEquiv hN X Y m).val ≪≫ (globalEquiv hN Y Z k).val := by
  apply (globalEquiv_spec hN X Z l).unique (by omega)
  rw [e]
  exact (globalEquiv_spec hN X Y m).trans (globalEquiv_spec hN Y Z k)

theorem globalEquiv_base (m : GlobalArrows X Y) (f : A →ₐ[ℂ] B)
    (k : GlobalArrows (X.base f.toRingHom) (Y.base f.toRingHom))
    (e : k.val = Point.base f m.val) :
    globalEquiv hN _ _ k = (globalEquiv hN X Y m).base f := by
  apply Subtype.ext
  apply (globalEquiv_spec hN _ _ k).unique (by omega)
  rw [e]
  exact (globalEquiv_spec hN X Y m).base _ _ f.toRingHom rfl rfl

theorem globalEquiv_symm_base (u : PairIso X Y) (f : A →ₐ[ℂ] B) :
    (globalEquiv hN _ _).symm (u.base f) = ((globalEquiv hN X Y).symm u).base f := by
  apply (globalEquiv hN _ _).injective
  rw [globalEquiv_base hN X Y ((globalEquiv hN X Y).symm u) f (((globalEquiv hN X Y).symm u).base f) rfl,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem globalEquiv_one (m : GlobalArrows X X) (e : m.val = 1) :
    (globalEquiv hN X X m).val = Iso.refl _ := by
  apply (globalEquiv_spec hN X X m).unique (by omega)
  rw [e]
  exact (Induces.refl X.equation).projects

theorem globalEquiv_inv (m : GlobalArrows X Y) (k : GlobalArrows Y X) (e : k.val = m.val⁻¹) :
    (globalEquiv hN Y X k).val = (globalEquiv hN X Y m).val.symm := by
  apply (globalEquiv_spec hN Y X k).unique (by omega)
  rw [e]
  exact (globalEquiv_spec hN X Y m).symm

end NcCubic.Paper.Moving

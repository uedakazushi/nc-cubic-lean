/- The PGL action on two represented smooth cubics describes all
scheme isomorphisms over every affine complex base. This statement
uses arbitrary projective points and does not require a global
lift to a linear transformation. -/
module
public import NcCubic.PolarSpreadDescent
public import NcCubic.PolarMovingFinal
public import NcCubic.PolarMovingPush

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open CategoryTheory Family RelativePGL
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- The action groupoid's arrows on two representatives. -/
abbrev GlobalArrows (X Y : Representative (n+1) A) :=
  {m : Point (n+1) A // RelativePGL.Arrow m X Y}

abbrev CubicArrows (F G : Equation (n+1) A) :=
  GlobalArrows ⟨F,0⟩ ⟨G,0⟩

variable {X Y : Representative (n+1) A} {F G : Equation (n+1) A}

theorem GlobalArrows.isomorphism (hN : 2 ≤ n+1) (m : GlobalArrows X Y) :
    ∃! φ : over X.equation ≅ over Y.equation, Projects φ m.val.val := by
  apply Projects.exists_iso hN
  intro p _
  let f := IsScalarTower.toAlgHom ℂ A (Localization.AtPrime p)
  obtain ⟨g,hg,he⟩ := (arrow_iff _ _ _).mp m.property _ f
  have hu := (carries_change _ _ _).mp he
  exact ⟨g,congrArg Subtype.val hg,
    congrArg (fun z : Representative (n+1) (Localization.AtPrime p) => z.equation.form) hu⟩

theorem Projects.cubic {φ : over F ≅ over G} {m : Point (n+1) A} (h : Projects φ m.val) :
    RelativePGL.Arrow m ⟨F,0⟩ ⟨G,0⟩ := by
  rw [arrow_iff]
  intro B _ _ _ f
  obtain ⟨g,hg,hc,_⟩ := h B f.toRingHom
  refine ⟨g,Subtype.ext hg,(carries_change _ _ _).mpr (Representative.ext (Equation.ext hc) ?_)⟩
  simp [Representative.scale,Representative.change,Representative.base,tensorBase]

theorem projects_global (hN : 5 ≤ n+1) (φ : over F ≅ over G) :
    ∃! m : Point (n+1) A, Projects φ m.val := by
  apply point_of_stalks (by omega)
  intro p _
  exact local_linear hN _ _ _

def globalCubicEquiv (hN : 5 ≤ n+1) (F G : Equation (n+1) A) :
    CubicArrows F G ≃ (over F ≅ over G) where
  toFun m := (m.isomorphism (by omega)).choose
  invFun φ := ⟨(projects_global hN φ).choose,(projects_global hN φ).choose_spec.1.cubic⟩
  left_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    exact (projects_global hN (m.isomorphism (by omega)).choose).choose_spec.1.ext
      (by omega) (m.isomorphism (by omega)).choose_spec.1
  right_inv φ := by
    let m : CubicArrows F G :=
      ⟨(projects_global hN φ).choose,(projects_global hN φ).choose_spec.1.cubic⟩
    exact (m.isomorphism (by omega)).choose_spec.1.unique (by omega)
      (projects_global hN φ).choose_spec.1

variable (hN : 5 ≤ n+1) (F G : Equation (n+1) A)

theorem globalCubicEquiv_spec (m : CubicArrows F G) :
    Projects (globalCubicEquiv hN F G m) m.val.val :=
  (m.isomorphism (by omega)).choose_spec.1

theorem globalCubicEquiv_local (m : CubicArrows F G) [IsLocalRing B] (f : A →ₐ[ℂ] B) :
    ∃ g : Change (n+1) B, Point.change g = Point.base f m.val ∧
      Induces (baseIso F G f.toRingHom (globalCubicEquiv hN F G m)) g := by
  obtain ⟨g,hg,hφ⟩ := globalCubicEquiv_spec hN F G m B f.toRingHom
  exact ⟨g,Subtype.ext hg,hφ⟩

theorem globalCubicEquiv_trans (H : Equation (n+1) A)
    (m : CubicArrows F G) (k : CubicArrows G H) (l : CubicArrows F H)
    (e : l.val = k.val * m.val) :
    globalCubicEquiv hN F H l = globalCubicEquiv hN F G m ≪≫ globalCubicEquiv hN G H k := by
  apply (globalCubicEquiv_spec hN F H l).unique (by omega)
  rw [e]
  exact (globalCubicEquiv_spec hN F G m).trans (globalCubicEquiv_spec hN G H k)

theorem globalCubicEquiv_base (m : CubicArrows F G) (f : A →ₐ[ℂ] B)
    (k : CubicArrows (F.base f.toRingHom) (G.base f.toRingHom))
    (e : k.val = Point.base f m.val) :
    globalCubicEquiv hN _ _ k = baseIso F G f.toRingHom (globalCubicEquiv hN F G m) := by
  apply (globalCubicEquiv_spec hN _ _ k).unique (by omega)
  rw [e]
  exact (globalCubicEquiv_spec hN F G m).base _ _ f.toRingHom rfl rfl

theorem globalCubicEquiv_one (m : CubicArrows F F) (e : m.val = 1) :
    globalCubicEquiv hN F F m = Iso.refl _ := by
  apply (globalCubicEquiv_spec hN F F m).unique (by omega)
  rw [e]
  exact (Induces.refl F).projects

theorem globalCubicEquiv_inv (m : CubicArrows F G) (k : CubicArrows G F)
    (e : k.val = m.val⁻¹) :
    globalCubicEquiv hN G F k = (globalCubicEquiv hN F G m).symm := by
  apply (globalCubicEquiv_spec hN G F k).unique (by omega)
  rw [e]
  exact (globalCubicEquiv_spec hN F G m).symm

namespace GlobalArrows

def forget (h : 2 ≤ n+1) (m : GlobalArrows X Y) : CubicArrows X.equation Y.equation :=
  ⟨m.val,(m.isomorphism h).choose_spec.1.cubic⟩

def base (m : GlobalArrows X Y) (f : A →ₐ[ℂ] B) :
    GlobalArrows (X.base f.toRingHom) (Y.base f.toRingHom) := by
  refine ⟨Point.base f m.val,?_⟩
  intro D _ _ _ d
  rw [Point.base_comp,← Representative.base_comp,← Representative.base_comp]
  exact m.property D (d.comp f)

def refl (X : Representative (n+1) A) : GlobalArrows X X := by
  refine ⟨1,?_⟩
  intro D _ _ _ d
  rw [Point.base_one,map_one,one_smul]

def trans {Z : Representative (n+1) A} (m : GlobalArrows X Y) (k : GlobalArrows Y Z) :
    GlobalArrows X Z := by
  refine ⟨k.val * m.val,?_⟩
  intro D _ _ _ d
  rw [Point.base_mul,map_mul,mul_smul,m.property D d,k.property D d]

def symm (m : GlobalArrows X Y) : GlobalArrows Y X := by
  refine ⟨m.val⁻¹,?_⟩
  intro D _ _ _ d
  rw [Point.base_inv,map_inv,← m.property D d,inv_smul_smul]

end GlobalArrows
end NcCubic.Paper.Moving

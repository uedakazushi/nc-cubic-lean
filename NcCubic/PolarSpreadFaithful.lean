/- Faithfulness of the projective action on the actual hypersurface.
The degree-two equations are identities in the chart rings, so this
also works over nonreduced bases. -/
module
public import NcCubic.PolarMovingChart
public import NcCubic.PolarMovingTangent
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open RelativePGL
open SchemeAut (over chartι transformed)
open CommRingCat (ofHom)
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A : Type} [CommRing A]
  {F G : Equation (n+1) A} {φ ψ : over F ≅ over G} {g k : Change (n+1) A}

/-- The standard basis and the all-ones vector test the scalar
condition over any coefficient ring, as in PaperLinearActionRigidity. -/
theorem scalar_of_minors (M : GLN (n+1) A)
    (h : ∀ i j, linearForm M.val i * X j = X i * linearForm M.val j) :
    ∃ u : Aˣ, M = scalar (n+1) u := by
  have he (x : Fin (n+1) → A) (i j : Fin (n+1)) :
      M.val.mulVec x i * x j = x i * M.val.mulVec x j := by
    simpa [linearForm,Matrix.mulVec,dotProduct] using congrArg (eval x) (h i j)
  have off (i j : Fin (n+1)) (hne : i ≠ j) : M.val i j = 0 := by
    simpa [Matrix.mulVec_single_one,Pi.single_apply,hne,hne.symm] using he (Pi.single j 1) i j
  have hd (i : Fin (n+1)) : M.val.mulVec 1 i = M.val i i := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [off i j hj.symm,zero_mul]
    · simp
  let a : Fin (n+1) := 0
  have hu : IsUnit (M.val a a) := by
    have hm : (M.val * M.inv) a a = 1 := by rw [M.val_inv]; simp
    rw [Matrix.mul_apply,Finset.sum_eq_single a] at hm
    · exact isUnit_iff_exists_inv.mpr ⟨_,hm⟩
    · intro j _ hj
      rw [off a j hj.symm,zero_mul]
    · simp
  refine ⟨hu.unit,Units.ext (Matrix.ext ?_)⟩
  intro i j
  rw [scalar_entry]
  by_cases hij : i = j
  · subst j
    simpa [hd] using he 1 i a
  · rw [ite_eq_right hij,off i j hij]

theorem Induces.kernel (hN : 2 ≤ n+1) (h : Induces (Iso.refl (over F)) g) :
    Matrix.ProjGenLinGroup.mk g.1 = 1 := by
  obtain ⟨hg,he⟩ := h
  have hid : LinearChange.map F F g hg = 𝟙 _ := congrArg (fun a => a.hom.left) he
  have hr (i k : Fin (n+1)) : F.chart i (linearForm g.1.val k) =
      F.chart i (linearForm g.1.val i) * F.chart i (X k) := by
    exact LinearChange.transformed_ratio F F g hg i i (RingHom.id _) (RingHom.id _)
      (by rw [hid,Category.comp_id]) k
  have hx (i j : Fin (n+1)) :
      linearForm g.1.val i * X j = X i * linearForm g.1.val j := by
    have hd := ((linearForm_degree g.1.val i).mul (isHomogeneous_X A j)).sub
      ((isHomogeneous_X A i).mul (linearForm_degree g.1.val j))
    apply sub_eq_zero.mp
    apply short_degree F (by decide : 1+1 < 3) hd
    rw [F.dvd_iff_chart hN hd]
    intro a
    rw [map_sub,map_mul,map_mul,hr a i,hr a j]
    ring
  obtain ⟨u,hu⟩ := scalar_of_minors g.1 hx
  rw [hu,Matrix.ProjGenLinGroup.mk_scalar]

theorem center_injective : Function.Injective (Change.center (n+1) (A := A)) := by
  intro u v h
  apply Units.ext
  have he : (scalar (n+1) u).val 0 0 = (scalar (n+1) v).val 0 0 :=
    congrArg (fun z : Change (n+1) A => z.1.val 0 0) h
  simpa only [scalar_entry,ite_true] using he

theorem Induces.projective_iff (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces ψ k) :
    φ = ψ ↔ Matrix.ProjGenLinGroup.mk g.1 = Matrix.ProjGenLinGroup.mk k.1 := by
  constructor
  · rintro rfl
    have he : Induces (Iso.refl (over F)) (g⁻¹*k) := by simpa using h'.trans h.symm
    have hu := he.kernel hN
    rw [Prod.fst_mul,Prod.fst_inv,map_mul,map_inv,inv_mul_eq_one] at hu
    exact hu
  · intro e
    obtain ⟨hg,rfl⟩ := h
    obtain ⟨hk,rfl⟩ := h'
    exact iso_ext (LinearChange.map_eq F G g hg k hk e)

theorem Induces.projective_eq (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k) :
    Matrix.ProjGenLinGroup.mk g.1 = Matrix.ProjGenLinGroup.mk k.1 :=
  (h.projective_iff hN h').mp rfl

theorem Induces.mul_center (h : Induces φ g) (u : Aˣ) :
    Induces φ (g * Change.center (n+1) u) := by
  obtain ⟨hg,rfl⟩ := h
  have hc : Change.cubic (g * Change.center (n+1) u) F.form = G.form := by
    rw [Change.cubic_mul,Change.center_cubic u F.homogeneous,hg]
  exact ⟨hc,iso_ext (LinearChange.map_eq F G _ hc g hg (by
    rw [Prod.fst_mul,map_mul,Change.center,Matrix.ProjGenLinGroup.mk_scalar,mul_one]))⟩

/-- Equality of the two geometric arrows recovers the change of
matrix and the change of equation scalar, with weights one and three. -/
theorem Induces.unique_center (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k) :
    ∃! u : Aˣ, g * Change.center (n+1) u = k := by
  obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp ((h.projective_iff hN h').mp rfl)
  have he : (g * Change.center (n+1) u).1 = k.1 := hu
  have hg := (h.mul_center u).choose
  have hk := h'.choose
  have ha : Change.cubic (k.1,(g * Change.center (n+1) u).2) F.form = G.form := by
    exact (congrArg (fun M => Change.cubic (M,(g * Change.center (n+1) u).2) F.form)
      he.symm).trans hg
  have e : g * Change.center (n+1) u = k :=
    Prod.ext he (scale_unique F G k.1 ha hk)
  exact ⟨u,e,fun v hv => center_injective (mul_left_cancel (hv.trans e.symm))⟩

theorem Induces.center_iff (hN : 2 ≤ n+1) (h : Induces φ g) :
    Induces φ k ↔ ∃! u : Aˣ, g * Change.center (n+1) u = k := by
  refine ⟨h.unique_center hN,?_⟩
  rintro ⟨u,rfl,_⟩
  exact h.mul_center u

theorem Induces.equal (h : Induces φ g) (h' : Induces ψ g) : φ = ψ := by
  obtain ⟨hg,rfl⟩ := h
  obtain ⟨hk,rfl⟩ := h'
  rfl

theorem Induces.eq_iff_center (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces ψ k) :
    φ = ψ ↔ ∃! u : Aˣ, g * Change.center (n+1) u = k :=
  ⟨fun e => h.unique_center hN (e.symm ▸ h'),fun hc => ((h.center_iff hN).mpr hc).equal h'⟩

/-- The unique scalar relating two representatives of one arrow. -/
def Induces.centerRatio (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k) : Aˣ :=
  (h.unique_center hN h').exists.choose

theorem Induces.centerRatio_spec (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k) :
    g * Change.center (n+1) (h.centerRatio hN h') = k :=
  (h.unique_center hN h').exists.choose_spec

theorem Induces.centerRatio_id (hN : 2 ≤ n+1) (h : Induces φ g) : h.centerRatio hN h = 1 := by
  apply (h.unique_center hN h).unique (h.centerRatio_spec hN h)
  simp [Change.center]

theorem center_mul (u v : Aˣ) :
    Change.center (n+1) (u*v) = Change.center (n+1) u * Change.center (n+1) v :=
  Prod.ext (map_mul _ _ _) (mul_pow _ _ _)

theorem Induces.centerRatio_mul (hN : 2 ≤ n+1)
    (h : Induces φ g) (h' : Induces φ k) {l : Change (n+1) A} (h'' : Induces φ l) :
    h.centerRatio hN h' * h'.centerRatio hN h'' = h.centerRatio hN h'' := by
  apply (h.unique_center hN h'').unique _ (h.centerRatio_spec hN h'')
  rw [center_mul,← mul_assoc,h.centerRatio_spec hN h',h'.centerRatio_spec hN h'']

variable {B : Type} [CommRing B]

theorem center_base (e : A →+* B) (u : Aˣ) :
    Change.base e (Change.center (n+1) u) =
      Change.center (n+1) (Units.map e.toMonoidHom u) :=
  Prod.ext (Matrix.GeneralLinearGroup.map_scalar _ _) (map_pow (Units.map e.toMonoidHom) _ _)

theorem Induces.centerRatio_base (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k)
    (F' G' : Equation (n+1) B) (e : A →+* B) (hF : F'.form = map e F.form)
    (hG : G'.form = map e G.form) :
    (h.change F' G' e hF hG).centerRatio hN (h'.change F' G' e hF hG) =
      Units.map e.toMonoidHom (h.centerRatio hN h') := by
  apply ((h.change F' G' e hF hG).unique_center hN (h'.change F' G' e hF hG)).unique
    ((h.change F' G' e hF hG).centerRatio_spec hN (h'.change F' G' e hF hG))
  rw [← center_base,← map_mul,h.centerRatio_spec hN h']

end NcCubic.Paper.Moving

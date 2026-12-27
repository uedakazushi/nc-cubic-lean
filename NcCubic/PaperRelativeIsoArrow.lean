/- Complex points. The arrows in the projective presentation between
two pairs are precisely the isomorphisms carrying one bivector to the
other. -/
module
public import NcCubic.PaperRelativeIso

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeIso
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction
open RelativePGL LocalTotal
open LinearChange (overIso Pushes)
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hN : 5 ≤ n+1)
  {F G : Equation (n+1) ℂ} (g : Change (n+1) ℂ) (hg : Change.cubic g F.form = G.form)
  (k : Change (n+1) ℂ) (hk : Change.cubic k F.form = G.form)

include hN in
theorem change_eq_iff :
    Point.change g = Point.change k ↔ overIso F G g hg = overIso F G k hk := by
  rw [Point.change_eq_iff]
  constructor
  · intro h
    apply Iso.ext
    apply Over.OverMorphism.ext
    exact LinearChange.map_eq F G g hg k hk h
  intro h
  have hm : LinearChange.map F G g hg = LinearChange.map F G k hk :=
    congrArg (fun t : over F ≅ over G => t.hom.left) h
  have hi := LinearChange.inverse F G k hk
  have hp : Change.cubic (k⁻¹*g) F.form = F.form := by
    rw [Change.cubic_mul,hg,hi]
  have he : LinearChange.map F F (k⁻¹*g) hp = 𝟙 _ := by
    rw [LinearChange.map_mul F G F g hg k⁻¹ hi hp,hm]
    exact LinearChange.map_cancel F G k hk k⁻¹ hi (inv_mul_cancel k)
  have hr : Represents F 1 (k⁻¹*g).1.val := by
    intro x hx hf
    have hpt := point_of_change (k⁻¹*g) hp x hx hf
    rw [he] at hpt
    exact ⟨_,hpt⟩
  rw [eq_comm,← inv_mul_eq_one,← map_inv,← map_mul]
  exact hr.mk_one F (by omega)

variable (X Y : Representative (n+1) ℂ)

abbrev CarriesBivector (φ : over X.equation ≅ over Y.equation) : Prop :=
  Pushes X.equation Y.equation φ (X.equation.bivector X.tensor) (Y.equation.bivector Y.tensor)

def IsArrow (φ : over X.equation ≅ over Y.equation) (m : Point (n+1) ℂ) : Prop :=
  ∃ g : Change (n+1) ℂ, Point.change g = m ∧
    ∃ hg : Change.cubic g X.equation.form = Y.equation.form,
      overIso X.equation Y.equation g hg = φ

theorem identity : IsArrow X X (Iso.refl _) 1 := by
  refine ⟨1,rfl,Change.cubic_one _,?_⟩
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact LinearChange.map_one _ _

theorem compose {Z : Representative (n+1) ℂ}
    {φ : over X.equation ≅ over Y.equation} {ψ : over Y.equation ≅ over Z.equation}
    {m r : Point (n+1) ℂ} (h : IsArrow X Y φ m) (h' : IsArrow Y Z ψ r) :
    IsArrow X Z (φ ≪≫ ψ) (r*m) := by
  obtain ⟨g,rfl,hg,rfl⟩ := h
  obtain ⟨k,rfl,hk,rfl⟩ := h'
  have hc : Change.cubic (k*g) X.equation.form = Z.equation.form := by
    rw [Change.cubic_mul,hg,hk]
  refine ⟨_,Point.change_mul k g,hc,?_⟩
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact LinearChange.map_mul _ _ _ g hg k hk hc

theorem inverse {φ : over X.equation ≅ over Y.equation} {m : Point (n+1) ℂ}
    (h : IsArrow X Y φ m) : IsArrow Y X φ.symm m⁻¹ := by
  obtain ⟨g,rfl,hg,rfl⟩ := h
  refine ⟨_,Point.change_inv g,LinearChange.inverse _ _ g hg,?_⟩
  apply Iso.ext
  apply Over.OverMorphism.ext
  rfl

include hN in
theorem arrow_exists (φ : over X.equation ≅ over Y.equation) :
    ∃! m, IsArrow X Y φ m := by
  obtain ⟨g,hg,rfl⟩ := exists_change hN φ
  refine ⟨Point.change g,⟨g,rfl,hg,rfl⟩,?_⟩
  rintro _ ⟨k,rfl,hk,h⟩
  exact (change_eq_iff hN k hk g hg).mpr h

include hN in
theorem arrow_iff {φ : over X.equation ≅ over Y.equation} {m : Point (n+1) ℂ}
    (h : IsArrow X Y φ m) : CarriesBivector X Y φ ↔ GeometricArrow m X Y := by
  obtain ⟨g,rfl,hg,rfl⟩ := h
  constructor
  · exact fun e => ⟨g,rfl,hg,e⟩
  rintro ⟨k,he,hk,hk'⟩
  rw [← (change_eq_iff hN k hk g hg).mp he]
  exact hk'

include hN in
theorem arrow_bijection :
    ∃ e : {φ // CarriesBivector X Y φ} ≃ {m // GeometricArrow m X Y},
      ∀ φ, IsArrow X Y φ.val (e φ).val := by
  choose m hm hu using arrow_exists hN X Y
  let f (φ : {φ // CarriesBivector X Y φ}) : {m // GeometricArrow m X Y} :=
    ⟨m φ.val,(arrow_iff hN X Y (hm _)).mp φ.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨φ,hφ⟩ ⟨ψ,hψ⟩ e
      have he : m φ = m ψ := congrArg Subtype.val e
      obtain ⟨g,hg,hg',eg⟩ := hm φ
      obtain ⟨k,hk,hk',ek⟩ := hm ψ
      exact Subtype.ext (eg.symm.trans (((change_eq_iff hN g hg' k hk').mp
        (hg.trans (he.trans hk.symm))).trans ek))
    · rintro ⟨z,g,hg,hg',h⟩
      exact ⟨⟨_,h⟩,Subtype.ext (hu _ _ ⟨g,hg,hg',rfl⟩).symm⟩
  exact ⟨Equiv.ofBijective f hf, fun φ => hm φ.val⟩

include hN in
/-- The same bijection written in terms of the PGL action on
the projective classes of the two pairs. -/
theorem arrows :
    ∃ e : {φ // CarriesBivector X Y φ} ≃
      {m : Point (n+1) ℂ // (localEquiv (n+1) ℂ).symm m •
        localClass X = localClass Y}, ∀ φ, IsArrow X Y φ.val (e φ).val := by
  obtain ⟨e,h⟩ := arrow_bijection hN X Y
  let f := Equiv.subtypeEquivRight fun m => (geometric_local hN m X Y).symm
  exact ⟨e.trans f,h⟩

end NcCubic.Paper.RelativeIso

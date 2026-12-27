/- At a field-valued point of the actual zero scheme, every bracket
vanishes, and the point lies on one of the two specified curves. -/
module
public import NcCubic.PaperEllipticOriginalTangent

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry
open Degeneracy (space chart)
open Bondal (power powerIdeal)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Z Y : Scheme} {p : Z ⟶ Y} (π : AlgebraicBivector p)

private theorem alternation_eq {R : Type*} [CommRing R] (B : R → R → R)
    (v : Fin 1 × Bool → R) (hsym : ∀ a b, B a b = -B b a) :
    (∑ σ : Equiv.Perm (Fin 1 × Bool), (Equiv.Perm.sign σ : ℤ) •
      ∏ i, B (v (σ (i,false))) (v (σ (i,true)))) = 2 * B (v (0,false)) (v (0,true)) := by
  let x : Fin 1 × Bool := (0,false)
  let y : Fin 1 × Bool := (0,true)
  have hn : x ≠ y := by decide
  have hs : (1 : Equiv.Perm (Fin 1 × Bool)) ≠ Equiv.swap x y := by
    intro h
    apply hn
    exact (congrArg (fun σ : Equiv.Perm (Fin 1 × Bool) => σ x) h).trans (Equiv.swap_apply_left _ _)
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 1 × Bool))) = {1,Equiv.swap x y} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Finset.card_pair hs]
    rfl
  rw [he,Finset.sum_pair hs,Equiv.Perm.sign_swap hn,map_one,Fin.prod_univ_one,Fin.prod_univ_one]
  simp only [Equiv.Perm.one_apply,Units.val_one,Units.val_neg,one_smul,neg_smul]
  change _ + - B (v (Equiv.swap x y x)) (v (Equiv.swap x y y)) = _
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,hsym (v y) (v x),neg_neg,two_mul]

theorem alternation (U : Z.Opens) (v : Fin 1 × Bool → Γ(Z,U)) :
    power π 0 U v =
      2 * (algebraicBivectorBracket p π).bracket U (v (0,false)) (v (0,true)) := by
  exact alternation_eq (R := Γ(Z,U)) ((algebraicBivectorBracket p π).bracket U) v
    ((algebraicBivectorBiderivation p π).skew U)

theorem bracket_zero {R : Type} [Field R] (U : Z.affineOpens) (ψ : Γ(Z,U.1) →+* R)
    (h2 : (2 : R) ≠ 0) :
    (powerIdeal π 0).ideal U ≤ RingHom.ker ψ ↔
      ∀ x y, ψ ((algebraicBivectorBracket p π).bracket U.1 x y) = 0 := by
  rw [Bondal.powerIdeal_ideal,Ideal.span_le]
  constructor
  · intro h x y
    let v : Fin 1 × Bool → Γ(Z,U.1) := fun i => if i.2 then y else x
    have hz : ψ (power π 0 U.1 v) = 0 := h ⟨v,rfl⟩
    rw [alternation,map_mul,map_ofNat] at hz
    exact (mul_eq_zero.mp hz).resolve_left h2
  · rintro h _ ⟨v,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,alternation,map_mul,h,mul_zero]

variable (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (hz : ((powerIdeal π 0).subschemeι ≫ r).ker = rankIdeal hg 0)
    {u : Coord} {R : Type} [Field R] (ψ : A r u →+* R)

include hz hr in
theorem on_axis (hx : (powerIdeal π 0).ideal (openAt r u) ≤ RingHom.ker ψ) :
    ∃ s, (axis hg s).toIdeal ≤ RingHom.ker (ψ.comp (value r u)) := by
  rw [zero_pair_on r hg hr _ hz,Scheme.IdealSheafData.ideal_inf,Pi.inf_apply,
    Ideal.IsPrime.inf_le (RingHom.ker_isPrime ψ)] at hx
  obtain ⟨s,hs⟩ : ∃ s, (curve r hg hr s).ker.ideal (openAt r u) ≤ RingHom.ker ψ :=
    hx.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  rw [curve_ideal,← axis_ker,chart_image,Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap] at hs
  exact ⟨s,hs⟩

end NcCubic.Paper.Split.Original

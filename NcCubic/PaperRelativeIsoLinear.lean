/- Linearize an isomorphism of two complex cubics. Compare the degree
of its composition with the inverse to that of the identity tuple. -/
module
public import NcCubic.PaperRelativeIsoLift
public import NcCubic.PolarDegree
public import NcCubic.PolarComposition
public import NcCubic.PolarDepthCone
public import NcCubic.PolarDepthSplit

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeIso
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction
open CanonicalHypersurface (embedding)
open Polar
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {F G : Equation (n+1) ℂ} (φ : over F ≅ over G) (hN : 5 ≤ n+1)

structure Coordinates (p : Tuple (n+1)) (d : ℕ) : Prop where
  homogeneous : ∀ i, (p i).IsHomogeneous d
  everywhere : Everywhere F p
  formula : Formula F φ p

include hN in
theorem coordinates : ∃ d p, Coordinates φ p d := by
  have hn : 3 ≤ n+1 := by omega
  obtain ⟨q,hq⟩ := frame_exists F φ hn
  obtain ⟨ι,f,d,p,hp⟩ := uniform_frames F φ hn
  have hs := Formal.split F hN d (Formal.table p) hp.pos
    (fun i j => hp.hom j.1 i.2) hp.minors hp.diagonal
  obtain ⟨v,hv,h⟩ := hp.generator hn hs hq
  obtain ⟨e,r,hh,he,hf⟩ := hq.globalize hn (local_depth F hN) hv h
  exact ⟨e,r,hh,he,hf⟩

variable {φ} {d e : ℕ} {p q : Tuple (n+1)}

theorem Coordinates.apply (hp : Coordinates φ p d)
    (x : Vec (n+1)) (hx : x ≠ 0) (hf : eval x F.form = 0) :
    ∃ h : eval (value p x) G.form = 0, φ.hom.left (point F x hx hf) =
      point G (value p x) (hp.everywhere x hx hf) h := by
  have hE := hp.formula x hx hf (hp.everywhere x hx hf)
  have hz : eval (value p x) G.form = 0 := by
    rw [← mem_ambientPoint _ (hp.everywhere x hx hf) G.homogeneous,← hE]
    change Q G G.form ∈ (φ.hom.left (point F x hx hf)).asHomogeneousIdeal
    rw [cone_rel]
    exact (φ.hom.left (point F x hx hf)).asHomogeneousIdeal.toIdeal.zero_mem
  refine ⟨hz,(embedding G.form G.homogeneous).isClosedEmbedding.injective ?_⟩
  rw [embedding_point,hE]

theorem Coordinates.compose (hp : Coordinates φ p d) (hq : Coordinates φ.symm q e) :
    Lift F 1 (substitute q p) (d*e) := by
  refine ⟨degree_substitute hp.homogeneous hq.homogeneous,?_,?_⟩
  · intro x hx hf
    obtain ⟨hz,-⟩ := hp.apply x hx hf
    rw [value_substitute]
    exact hq.everywhere _ (hp.everywhere x hx hf) hz
  · intro x hx hf
    obtain ⟨hz,he⟩ := hp.apply x hx hf
    rw [value_substitute]
    have ht := hq.formula _ (hp.everywhere x hx hf) hz
    rw [← he,Iso.symm_hom,← Scheme.Hom.comp_apply,← Over.comp_left,φ.hom_inv_id,Over.id_left] at ht
    exact ht

include hN in
theorem Coordinates.degree_one (hp : Coordinates φ p d) (hq : Coordinates φ.symm q e) :
    d = 1 := by
  have hc := hp.compose hq
  have hx : Everywhere F X := by
    intro x h _
    rwa [value_X]
  have he := degree_eq (by omega) (local_depth F hN) (fun i => isHomogeneous_X ℂ i)
    hc.homogeneous hx hc.everywhere (hc.parallel_X (by omega))
  exact Nat.eq_one_of_dvd_one ⟨e,he⟩

def MatrixOf (φ : over F ≅ over G) (M : Mat (n+1)) : Prop :=
  ∀ (x : Vec (n+1)) (hx : x ≠ 0) (hf : eval x F.form = 0), ∃ hy : M.mulVec x ≠ 0,
    ∃ h : eval (M.mulVec x) G.form = 0, φ.hom.left (point F x hx hf) =
      point G (M.mulVec x) hy h

variable (φ)
include hN in
theorem matrix_exists : ∃ M, MatrixOf φ M := by
  obtain ⟨d,p,hp⟩ := coordinates φ hN
  obtain ⟨e,q,hq⟩ := coordinates φ.symm hN
  have hd := hp.degree_one hN hq
  subst d
  let g : Mat (n+1) := Matrix.of fun i j => eval (0 : Vec (n+1)) (pderiv j (p i))
  have he (x : Vec (n+1)) : g.mulVec x = value p x := by
    funext i
    change (∑ j, eval (0 : Vec (n+1)) (pderiv j (p i)) * x j) = eval x (p i)
    rw [CubicDifferential.eval_linear (hp.homogeneous i) x 0]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨g,?_⟩
  intro x hx hf
  rw [he]
  exact ⟨hp.everywhere x hx hf,hp.apply x hx hf⟩

end NcCubic.Paper.RelativeIso

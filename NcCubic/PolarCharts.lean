/- A single local system of coordinates determines all the others
up to proportionality in the coordinate ring of the affine cone. -/
module
public import NcCubic.PolarCone
public import NcCubic.PaperLinearActionLocal
public import NcCubic.PaperLinearActionRatios

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable {N : ℕ} (F : Equation N ℂ)
abbrev value (p : Tuple N) (x : Vec N) : Vec N := eval x ∘ p
abbrev reduce (p : Tuple N) : Fin N → Cone F := Q F ∘ p
abbrev germ (p : Tuple N) : Fin N → Local F := loc F ∘ reduce F p

def Everywhere (p : Tuple N) : Prop :=
  ∀ x : Vec N, x ≠ 0 → eval x F.form = 0 → value p x ≠ 0

theorem ambient_parallel {x y : Vec N} (hx : x ≠ 0) (hy : y ≠ 0) (h : Parallel x y) :
    ambientPoint x hx = ambientPoint y hy := by
  obtain ⟨i,hi⟩ := exists_ne x hx
  let t := y i / x i
  have he : t • x = y := by
    funext j
    change (y i / x i) * x j = y j
    rw [div_mul_eq_mul_div,div_eq_iff hi,← h i j,mul_comm]
  have ht : t ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at he
    exact hy he.symm
  clear_value t
  subst y
  exact ambient_smul _ hx t ht hy

theorem reduce_ne {p : Tuple N} {x : Vec N} (hf : eval x F.form = 0)
    (hp : value p x ≠ 0) : reduce F p ≠ 0 := by
  intro h
  apply hp
  funext i
  exact (congrArg (evaluate F x hf) (congrFun h i)).trans (map_zero _)

theorem minor_test (hN : 3 ≤ N) {p q : Tuple N}
    (h : ∀ x, eval x F.form = 0 → Parallel (value p x) (value q x)) :
    Parallel (reduce F p) (reduce F q) := by
  intro i j
  apply sub_eq_zero.mp
  change Q F (p i) * Q F (q j) - Q F (q i) * Q F (p j) = 0
  rw [← map_mul,← map_mul,← map_sub,cone_zero]
  apply cone_dvd F hN
  intro x hx
  rw [map_sub,map_mul,map_mul]
  exact sub_eq_zero.mpr (h x hx i j)

end

variable {n : ℕ} (F : Equation (n+1) ℂ) (φ : Aut (over F))

def Describes (p : Tuple (n+1)) : Prop :=
  ∀ (x : Vec (n+1)) (hx : x ≠ 0) (h : eval x F.form = 0) (hp : value p x ≠ 0),
    embedding F.form F.homogeneous (φ.asIso.hom.left (point F x hx h)) =
      ambientPoint (value p x) hp

structure Chart (p : Tuple (n+1)) : Prop where
  homogeneous : ∃ d : ℕ, 0 < d ∧ ∀ i, (p i).IsHomogeneous d
  nonzero : reduce F p ≠ 0
  formula : Describes F φ p

theorem chart_at (x : Vec (n+1)) (hx : x ≠ 0) (hf : eval x F.form = 0) :
    ∃ p, Chart F φ p ∧ value p x ≠ 0 := by
  obtain ⟨d,p,hd,hp,h0,he⟩ := local_forms_pos F φ x hx hf
  exact ⟨p,⟨⟨d,hd,hp⟩,reduce_ne F hf h0,he⟩,h0⟩

theorem chart_exists (hN : 3 ≤ n+1) : ∃ p, Chart F φ p := by
  obtain ⟨x,hx,hf⟩ := cone_point F hN
  obtain ⟨p,hp,-⟩ := chart_at F φ x hx hf
  exact ⟨p,hp⟩

variable {F φ} {p q : Tuple (n+1)}

theorem Chart.parallel (hp : Chart F φ p) (hN : 3 ≤ n+1) (hq : Describes F φ q) :
    Parallel (reduce F p) (reduce F q) := by
  apply minor_test F hN
  intro x hf
  by_cases hz : value p x = 0
  · intro i j
    rw [hz]; simp
  by_cases hw : value q x = 0
  · intro i j
    rw [hw]; simp
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨d,hd,hh⟩ := hp.homogeneous
    exact hz (funext fun i => at_origin hd (hh i))
  exact cross ((hq x hx hf hw).symm.trans (hp.formula x hx hf hz))

theorem Chart.describes (hp : Chart F φ p) (hN : 3 ≤ n+1)
    (h : Parallel (reduce F p) (reduce F q)) : Describes F φ q := by
  have := domain F hN
  intro x hx hf hq
  obtain ⟨r,hr,hrx⟩ := chart_at F φ x hx hf
  have hpar := Parallel.trans hp.nonzero (hp.parallel hN hr.formula).symm h
  exact (hr.formula x hx hf hrx).trans
    (ambient_parallel hrx hq (hpar.map (evaluate F x hf)))

end NcCubic.Paper.Polar

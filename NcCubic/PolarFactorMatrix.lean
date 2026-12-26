/- A square matrix with repeated rows and columns records a finite
family of local formulas. Its diagonal entries have no common point
off the vertex. A splitting gives a generating column there. -/
module
public import NcCubic.PolarFactorAtlas
public import NcCubic.PolarBaseLocus

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open Family LinearAction MvPolynomial CategoryTheory
set_option maxHeartbeats 600000

variable {n d : ℕ} {F : Equation (n+1) ℂ} {φ : Aut (over F)}
variable {ι : Type} {p : ι → Tuple (n+1)}

def table (p : ι → Tuple (n+1)) (i j : ι × Fin (n+1)) := p j.1 i.2

namespace Columns
variable (hp : Columns F φ ι d p)
include hp

theorem minors : RankOne (fun i j => Q F (table p i j)) :=
  fun i j k l => hp.par j.1 l.1 i.2 k.2

theorem diagonal :
    vertex F ≤ (entries (fun i => Q F (table p i i))).radical := by
  apply (radical_iff F _).mpr
  intro x hx hf
  obtain ⟨i,a,ha⟩ := hp.cover x hx hf
  exact ⟨_,entry _ (i,a),ha⟩

theorem generator (hN : 3 ≤ n+1) (hs : Splits F (table p)) {q : Tuple (n+1)}
    (hq : Chart F φ q) :
    ∃ v, FreeAway (m F) v ∧ Parallel (germ F q) v := by
  have := domain F hN
  change ∃ r s : ι × Fin (n+1) → Cone F, ∀ i j, Q F (table p i j) = r i * s j at hs
  obtain ⟨r,s,he⟩ := hs
  obtain ⟨x,hx,hf⟩ := cone_point F hN
  obtain ⟨i,a,ha⟩ := hp.cover x hx hf
  let v : Fin (n+1) → Cone F := fun b => r (i,b)
  have hv (j : ι) (b c : Fin (n+1)) : Q F (p j b) = v b * s (j,c) :=
    he (i,b) (j,c)
  have hz : Q F (p i a) ≠ 0 := by
    intro h
    exact ha ((congrArg (evaluate F x hf) h).trans (map_zero _))
  rw [hv i a a] at hz
  have hs' : s (i,a) ≠ 0 := right_ne_zero_of_mul hz
  have hle : entries (fun j => Q F (table p j j)) ≤ entries v := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨j,b⟩,rfl⟩
    change Q F (p j b) ∈ entries v
    rw [hv j b b]
    exact Ideal.mul_mem_right _ _ (entry v b)
  have hV : FreeAway (vertex F) v := hp.diagonal.trans (Ideal.radical_mono hle)
  have hpar : Parallel (reduce F q) v := by
    have h := hq.parallel hN (hp.represents i)
    intro b c
    have e := h b c
    change Q F (q b) * Q F (p i c) = Q F (p i b) * Q F (q c) at e
    rw [hv i c a,hv i b a,← mul_assoc,mul_right_comm (v b)] at e
    exact mul_right_cancel₀ hs' e
  refine ⟨loc F ∘ v,?_,hpar.map (B := Local F) (loc F)⟩
  rw [free_iff]
  intro P hP hn
  exact (free_iff _).mp hV _ (hP.comap (loc F)) (localize_compl F hn)

end Columns
end NcCubic.Paper.Polar.Formal

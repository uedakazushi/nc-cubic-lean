/- Algebraization of the projective matrix over a noetherian local
ring. Only the finite list of degree d+1 coefficients of the linear
system enters Krull intersection. -/
module
public import NcCubic.PolarLinearApprox
public import NcCubic.PolarLinearChart
public import NcCubic.PolarLinearCongruence
public import NcCubic.PolarHomogenize

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family FiniteSystem IsLocalRing
set_option maxHeartbeats 400000

/-- A representative over each infinitesimal neighbourhood, reduced
to the identity, suffices. No compatible system and no completeness
hypothesis are needed. -/
theorem solve {n : ℕ} (hN : 3 ≤ n+1) {A : Type}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (e : A →+* ℂ) (hj : RingHom.ker e = maximalIdeal A)
    (F : Equation (n+1) A) (w : ∀ i, Fin (n+1) → F.Chart i)
    (b : ∀ i, F.Chart i) (h : Approximations F w b e hj) :
    ∃ M, Equations F w b M := by
  obtain ⟨d,W,H,hd,hW,hH,eW,eH⟩ := F.homogenize_family w b
  let _ := rows (n+1) d
  have hu (r : ℕ) (hr : 1 ≤ r) : ∃ x : Input (n+1) A,
      (1,0) - x ∈ fixed e (n+1) ∧ ∀ a, system F W H d x a ∈ (maximalIdeal A)^r := by
    let J := maximalIdeal A
    let q := Ideal.Quotient.mk (J^r)
    obtain ⟨M,hM,hq⟩ := h r hr
    obtain ⟨x,hx,he⟩ := lift_solution F W H hN hW hH w b eW eH q
      (Ideal.Quotient.mk_surjective (I := J^r)) M hq
    refine ⟨x,(fixed_iff e x).mpr ?_,fun a => Ideal.Quotient.eq_zero_iff_mem.mp (he a)⟩
    rw [← hx] at hM
    exact hM
  obtain ⟨x,hx,he⟩ := approximate (system F W H d) (fixed e (n+1)) (1,0) hu
  let M : GLN (n+1) A := (matrix_unit e hj x hx).unit
  exact ⟨M,(equations_iff F W H hN hW hH w b eW eH M).mpr
    (exact_solution F W H hd hW hH x he)⟩

end NcCubic.Paper.Moving

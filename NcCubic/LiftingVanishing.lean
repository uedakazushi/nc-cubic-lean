/- Negative twists have no sections on the components under
consideration. We use tuples of ordinary sections proportional to the
homogeneous coordinates, so this applies to the derivatives of sections
on thickenings as soon as the preceding order is understood. -/
module
public import NcCubic.LiftingProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory TopologicalSpace Geometry
open ProjectiveCoordinateDerivatives AffineSmoothness
attribute [local instance] alg
set_option maxHeartbeats 550000
variable {n : ℕ} {Y : Scheme} [LocallyConnectedSpace Y]

omit [LocallyConnectedSpace Y] in
theorem restrict_mult (w : Y.Opens) {f : Y ⟶ pt} {s t : Γ(Y,⊤)} {a b : ℂ}
    (hs : atOpen w s = coefficientMap f w a)
    (ht : atOpen w t = coefficientMap f w b)
    {U : Y.Opens} (g : Γ(Y,U)) (h : atOpen U s = g * atOpen U t) :
    coefficientMap f (w ⊓ U) a =
      res inf_le_right g * coefficientMap f (w ⊓ U) b := by
  have he := congrArg (res (show w ⊓ U ≤ U from inf_le_right)) h
  rw [map_mul,res_atOpen,res_atOpen] at he
  have hs' := congrArg (res (show w ⊓ U ≤ w from inf_le_left)) hs
  have ht' := congrArg (res (show w ⊓ U ≤ w from inf_le_left)) ht
  rw [res_atOpen,res_const] at hs' ht'
  exact hs'.symm.trans (he.trans (congrArg _ ht'))

/-- Inclusion in an affine chart would collapse the component if a
nonzero componentwise constant tuple were proportional to X. -/
theorem ratio_zero (i : Y ⟶ P n) [IsClosedImmersion i]
    (hd : ∀ x : Y, (connectedComponent x).Nontrivial)
    (s : Fin (n+1) → Γ(Y,⊤)) (hs : ∀ j, Piecewise (i ≫ base n) (s j))
    (hr : ∀ k j, let U := coordinateOpen k
      atOpen (i ⁻¹ᵁ U) (s j) = i.app U (coordinateRatio k j) * atOpen (i ⁻¹ᵁ U) (s k)) :
    ∀ j, s j = 0 := by
  intro j
  apply section_ext _ piece_cover
  intro x
  choose c hc using fun j => hs j x
  rw [hc,map_zero]
  suffices c j = 0 by rw [this,map_zero]
  by_contra hn
  apply (hd x).not_subsingleton
  apply collapse (base n) i coordinateOpen (fun k => (aff k).2) union_charts
  intro k V
  apply coordinates_constant (base n) i _ (coordinates k) (fun _ => rfl)
  intro l
  by_cases hv : ∃ y, y ∈ V
  · have : Nonempty V := ⟨⟨hv.choose,hv.choose_spec⟩⟩
    let φ := coefficientMap (i ≫ base n) V
    have he (a : Fin (n+1)) : φ (c a) =
        i.appLE (coordinateOpen k) V inf_le_right (coordinateRatio k a) * φ (c k) :=
      restrict_mult (piece x) (hc a) (hc k) _ (hr k a)
    have hk : c k ≠ 0 := by
      intro hk
      apply hn
      have H := he j
      rw [hk,map_zero,mul_zero] at H
      exact φ.injective (H.trans (map_zero φ).symm)
    refine ⟨c (k.succAbove l) / c k,?_⟩
    apply ((isUnit_iff_ne_zero.mpr hk).map φ).mul_left_inj.mp
    exact (he (k.succAbove l)).symm.trans (by
      change _ = φ _ * φ _
      rw [← map_mul,div_mul_cancel₀ _ hk])
  · exact ⟨0,empty_ext hv _ _⟩


omit [LocallyConnectedSpace Y] in
theorem derivatives_zero (I : (P n).IdealSheafData) (q : ℕ)
    [LocallyConnectedSpace (I^q).subscheme]
    (hd : ∀ x : (I^q).subscheme, (connectedComponent x).Nontrivial)
    (hc : ∀ s : Sec (I^q), Piecewise ((I^q).subschemeι ≫ base n) s)
    (s : Sec (I^(q+1))) (k : Fin (n+1)) (a : Γ(P n,coordinateOpen k))
    (ha : Rep (I^(q+1)) s a) (j l : Fin (n+1)) :
    opD j l (coordinateOpen k) a ∈ (I.ideal (aff k))^q := by
  have := separated n
  let J := I^q
  let i := J.subschemeι
  choose t ht using fun r : Fin (n+1) =>
    derivative I s (opD r l) (fun h => res_opD r l h)
  have hp (p r : Fin (n+1)) :
      atOpen (i ⁻¹ᵁ coordinateOpen p) (t r) =
        i.app (coordinateOpen p) (coordinateRatio p r) * atOpen (i ⁻¹ᵁ coordinateOpen p) (t p) := by
    obtain ⟨b,hb⟩ := lift_sec _ s (aff p)
    have e (u : Fin (n+1)) :
        i.app (coordinateOpen p) (opD u l (coordinateOpen p) b) =
          atOpen (i ⁻¹ᵁ coordinateOpen p) (t u) := ht u _ b hb
    rw [← e, ← e p,opD_ratio,map_mul]
  have hz := ratio_zero i hd t (fun _ => hc _) hp j
  have he := ht j (aff k) a ha
  unfold Rep at he
  rw [hz,map_zero] at he
  change opD j l (coordinateOpen k) a ∈ J.ideal (aff k)
  rw [← J.ker_subschemeι_app (aff k)]
  exact he

end NcCubic.Paper.Lifting

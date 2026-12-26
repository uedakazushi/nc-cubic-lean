/- Euler contraction forces a constant form to vanish on the cone.
Differentiate once in each tangent direction. Off-diagonal terms
cancel in pairs because brackets of tangent fields are tangent. -/
module

public import NcCubic.PaperVanishingChain

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
open Function (update update_of_ne)
variable {r n p : ℕ} {Z : Variety r n}

theorem swap_slots (A : Alt r p) (v : Fin p → Vec r) (x w : Vec r)
    {i j : Fin p} (h : i ≠ j) :
    A (update (update v j x) i w) = - A (update (update v i x) j w) := by
  rw [← A.map_swap _ h]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp
  by_cases hj : k = j
  · subst k
    simp [h,h.symm]
  simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem sum_euler (hp : 0 < p) (T : Fin p → Fin p → ℂ) (c : ℂ)
    (hd : ∀ i, T i i = c) (ho : ∀ i j, i ≠ j → T i j + T j i = 0)
    (hr : ∀ i, ∑ j, T i j = 0) : c = 0 := by
  have he (i : Fin p) : (∑ j, (T i j + T j i)) = c+c := by
    rw [Finset.sum_eq_single i,hd]
    · exact fun j _ hj => ho i j hj.symm
    · simp
  have h : (∑ _i : Fin p, (c+c)) = (0 : ℂ) := by
    rw [← Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => T j i)]
    simp [hr]
  have hz : (p : ℂ) * (2 * c) = 0 := by simpa [two_mul] using h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr hp.ne'))).resolve_left (by norm_num)

theorem tangent_all {V : FieldVec r} (hV : Z.jac.mulVec V = 0) (x : Z.Point) :
    atPoint x V ∈ tangent x := by
  rw [mem_tangent]
  ext i
  have he := congrArg (eval x.coord) (congrFun hV i)
  rw [RingHom.map_mulVec,Pi.zero_apply,map_zero] at he
  exact he

theorem constant_horizontal (hp : 0 < p) (A : Alt r p)
    (ha : ∀ (a : Z.Args p) (i : Fin p), a.v i = a.x.coord → A a.v = 0) (a : Z.Args p) :
    A a.v = 0 := by
  choose V hV hv using fun i => field_extend a.x (a.v i) (a.mem i)
  let W (i : Fin p) : Fin p → FieldVec r := update V i X
  let T (i j : Fin p) := A (update (update a.v i a.x.coord) j (diff a.x (a.v i) (W i j)))
  apply sum_euler hp T
  · intro i
    have he : diff a.x (a.v i) X = a.v i := by ext k; simp [diff]
    simp [T,W,he]
  · intro i j hij
    dsimp only [T,W]
    rw [update_of_ne hij.symm,update_of_ne hij,swap_slots _ _ _ _ hij,
      ← sub_eq_add_neg,← A.map_update_sub]
    let b := diff a.x (a.v i) (V j) - diff a.x (a.v j) (V i)
    have hb : b ∈ tangent a.x := diff_bracket _ _ _ (hV i) (hV j) (hv i) (hv j)
    let w := update (update a.v i a.x.coord) j b
    have hw (k : Fin p) : w k ∈ tangent a.x := by
      by_cases h : k = j
      · simpa [w,h] using hb
      by_cases h' : k = i
      · simpa [w,h',hij] using radial a.x
      simpa [w,h,h'] using a.mem k
    exact ha ⟨a.x,w,hw⟩ i (by change w i = _; simp [w,hij])
  · intro i
    have hm (y : Z.Point) (k : Fin p) : atPoint y (W i k) ∈ tangent y := by
      by_cases h : k = i
      · subst k
        simpa [W,atPoint,Function.comp_def] using radial y
      simpa [W,h] using tangent_all (hV k) y
    have hz (y : Z.Point) : eval y.coord (onFields A (W i)) = 0 := by
      rw [eval_onFields]
      refine ha ⟨y,atPoint y ∘ W i,hm y⟩ i ?_
      change atPoint y (W i i) = y.coord
      ext k
      simp [W,atPoint]
    have hd := D_tangent a.x (a.mem i) _ hz
    rw [diff_onFields] at hd
    have he : atPoint a.x ∘ W i = update a.v i a.x.coord := by
      funext k
      by_cases h : k = i
      · subst k
        ext j
        simp [atPoint,W]
      simp [W,h,hv]
    rw [he] at hd
    exact hd

theorem cone_vanishing (hp : 0 < p) (hn : p < n) (u : Z.Value p)
    (hr : Z.Regular u) (hw : Nonpositive u) (hs : Skew u) (hh : Horizontal u) :
    u = 0 := by
  obtain ⟨A,hA⟩ := constant_alt hn u hr hw hs
  funext a
  rw [← hA]
  exact constant_horizontal hp A (fun b i hi => (hA b).trans (hh b i hi)) a

end NcCubic.Paper.LowTwist.Variety

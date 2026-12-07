import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- A positive dilation above a fixed threshold, fixing the lower half-line. -/
def rootBend (c k x : ℝ) : ℝ :=
  c + min (x - c) 0 + k * max (x - c) 0

theorem rootBend_of_le (c k : ℝ) {x : ℝ} (hx : x ≤ c) :
    rootBend c k x = x := by
  simp only [rootBend, min_eq_left (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hx), mul_zero, add_zero]
  ring

theorem rootBend_of_ge (c k : ℝ) {x : ℝ} (hx : c ≤ x) :
    rootBend c k x = c + k * (x - c) := by
  simp only [rootBend, min_eq_right (sub_nonneg.mpr hx),
    max_eq_left (sub_nonneg.mpr hx), add_zero]

theorem strictMono_rootBend (c k : ℝ) (hk : 0 < k) :
    StrictMono (rootBend c k) := by
  intro x y hxy
  by_cases hx : x ≤ c
  · rw [rootBend_of_le c k hx]
    by_cases hy : y ≤ c
    · rwa [rootBend_of_le c k hy]
    · rw [rootBend_of_ge c k (le_of_not_ge hy)]
      have : 0 < k * (y - c) := mul_pos hk (sub_pos.mpr (lt_of_not_ge hy))
      linarith
  · have hcx : c ≤ x := le_of_not_ge hx
    have hcy : c ≤ y := hcx.trans hxy.le
    rw [rootBend_of_ge c k hcx, rootBend_of_ge c k hcy]
    nlinarith

theorem rootBend_inverse (c k : ℝ) (hk : 0 < k) (x : ℝ) :
    rootBend c k⁻¹ (rootBend c k x) = x := by
  by_cases hx : x ≤ c
  · rw [rootBend_of_le c k hx, rootBend_of_le c k⁻¹ hx]
  · have hcx : c ≤ x := le_of_not_ge hx
    have hcb : c ≤ rootBend c k x := by
      rw [rootBend_of_ge c k hcx]
      exact le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr hcx))
    rw [rootBend_of_ge c k⁻¹ hcb, rootBend_of_ge c k hcx]
    field_simp
    ring

def rootBendOrderIso (c k : ℝ) (hk : 0 < k) : ℝ ≃o ℝ where
  toFun := rootBend c k
  invFun := rootBend c k⁻¹
  left_inv := rootBend_inverse c k hk
  right_inv x := by
    simpa only [inv_inv] using rootBend_inverse c k⁻¹ (inv_pos.mpr hk) x
  map_rel_iff' := (strictMono_rootBend c k hk).le_iff_le

/-- Increasing homeomorphisms of the real line, continuous jointly with a
parameter in both directions. -/
structure IncreasingRealFamily (B : Type) [TopologicalSpace B] where
  map : B → (ℝ ≃o ℝ)
  continuous_map : Continuous (fun z : B × ℝ => map z.1 z.2)
  continuous_symm : Continuous (fun z : B × ℝ => (map z.1).symm z.2)

namespace IncreasingRealFamily

variable {B : Type} [TopologicalSpace B]

def refl : IncreasingRealFamily B where
  map _ := OrderIso.refl ℝ
  continuous_map := continuous_snd
  continuous_symm := continuous_snd

def const (e : ℝ ≃o ℝ) : IncreasingRealFamily B where
  map _ := e
  continuous_map := e.continuous.comp continuous_snd
  continuous_symm := e.symm.continuous.comp continuous_snd

def trans (F G : IncreasingRealFamily B) : IncreasingRealFamily B where
  map b := (F.map b).trans (G.map b)
  continuous_map := G.continuous_map.comp (continuous_fst.prodMk F.continuous_map)
  continuous_symm := F.continuous_symm.comp (continuous_fst.prodMk G.continuous_symm)

def symm (F : IncreasingRealFamily B) : IncreasingRealFamily B where
  map b := (F.map b).symm
  continuous_map := F.continuous_symm
  continuous_symm := F.continuous_map

/-- The associated homeomorphism preserves the parameter exactly. -/
def homeomorph (F : IncreasingRealFamily B) : B × ℝ ≃ₜ B × ℝ where
  toFun z := (z.1, F.map z.1 z.2)
  invFun z := (z.1, (F.map z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk F.continuous_map
  continuous_invFun := continuous_fst.prodMk F.continuous_symm

def translate (c : B → ℝ) (hc : Continuous c) : IncreasingRealFamily B where
  map b := OrderIso.addRight (c b)
  continuous_map := continuous_snd.add (hc.comp continuous_fst)
  continuous_symm := continuous_snd.sub (hc.comp continuous_fst)

/-- Bend each line above a continuously varying threshold, with a positive
continuously varying dilation. -/
def bend (c k : B → ℝ) (hc : Continuous c) (hk : Continuous k)
    (hpos : ∀ b, 0 < k b) : IncreasingRealFamily B where
  map b := rootBendOrderIso (c b) (k b) (hpos b)
  continuous_map := by
    change Continuous (fun z : B × ℝ => rootBend (c z.1) (k z.1) z.2)
    unfold rootBend
    fun_prop
  continuous_symm := by
    change Continuous (fun z : B × ℝ => rootBend (c z.1) (k z.1)⁻¹ z.2)
    unfold rootBend
    exact ((hc.comp continuous_fst).add
      ((continuous_snd.sub (hc.comp continuous_fst)).min continuous_const)).add
        (((hk.comp continuous_fst).inv₀ (fun z => (hpos z.1).ne')).mul
          ((continuous_snd.sub (hc.comp continuous_fst)).max continuous_const))

/-- Two continuous, strictly ordered lists of real functions can be matched
by increasing homeomorphisms, continuously in the parameter. -/
theorem exists_matching (n : ℕ) (a b : Fin n → B → ℝ)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    (hoa : ∀ x, StrictMono (fun i => a i x))
    (hob : ∀ x, StrictMono (fun i => b i x)) :
    ∃ F : IncreasingRealFamily B, ∀ x i, F.map x (a i x) = b i x := by
  induction n with
  | zero =>
      exact ⟨refl, fun _ i => Fin.elim0 i⟩
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨translate (fun x => b 0 x - a 0 x) ((hb 0).sub (ha 0)), ?_⟩
        intro x i
        have hi : i = 0 := by omega
        subst i
        change a 0 x + (b 0 x - a 0 x) = b 0 x
        ring
      · obtain ⟨F, hF⟩ := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
          (fun i => ha i.castSucc) (fun i => hb i.castSucc)
          (fun x => (hoa x).comp (by intro i j hij; exact hij))
          (fun x => (hob x).comp (by intro i j hij; exact hij))
        let p : Fin n := ⟨n - 1, by omega⟩
        let c : B → ℝ := b p.castSucc
        let d : B → ℝ := fun x => F.map x (a (Fin.last n) x)
        have hc : Continuous c := hb p.castSucc
        have hd : Continuous d :=
          F.continuous_map.comp (continuous_id.prodMk (ha (Fin.last n)))
        have hcd (x : B) : c x < d x := by
          change b p.castSucc x < F.map x (a (Fin.last n) x)
          rw [← hF x p]
          exact (F.map x).strictMono ((hoa x) (Fin.castSucc_lt_last p))
        have hcb (x : B) : c x < b (Fin.last n) x :=
          (hob x) (Fin.castSucc_lt_last p)
        let k : B → ℝ := fun x => (b (Fin.last n) x - c x) / (d x - c x)
        have hk : Continuous k :=
          ((hb (Fin.last n)).sub hc).div (hd.sub hc)
            (fun x => (sub_pos.mpr (hcd x)).ne')
        have hkp (x : B) : 0 < k x :=
          div_pos (sub_pos.mpr (hcb x)) (sub_pos.mpr (hcd x))
        let G := bend c k hc hk hkp
        refine ⟨F.trans G, ?_⟩
        intro x i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change rootBend (c x) (k x) (d x) = b (Fin.last n) x
          rw [rootBend_of_ge _ _ (hcd x).le]
          dsimp only [k]
          field_simp [(sub_pos.mpr (hcd x)).ne']
          ring
        · change rootBend (c x) (k x) (F.map x (a j.castSucc x)) = b j.castSucc x
          rw [hF x j]
          apply rootBend_of_le
          apply (hob x).monotone
          change j.val ≤ p.val
          dsimp only [p]
          omega

/-- Straighten a continuous ordered root list to its values at a basepoint,
with the identity as the homeomorphism at that basepoint. -/
theorem exists_matching_basepoint (n : ℕ) (r : Fin n → B → ℝ)
    (hr : ∀ i, Continuous (r i)) (ho : ∀ x, StrictMono (fun i => r i x))
    (b₀ : B) :
    ∃ F : IncreasingRealFamily B,
      (∀ x i, F.map x (r i b₀) = r i x) ∧ (∀ t, F.map b₀ t = t) := by
  obtain ⟨F, hF⟩ := exists_matching n (fun i _ => r i b₀) r
    (fun _ => continuous_const) hr (fun _ => ho b₀) ho
  refine ⟨(const (F.map b₀).symm).trans F, ?_, ?_⟩
  · intro x i
    change F.map x ((F.map b₀).symm (r i b₀)) = r i x
    rw [← hF b₀ i, (F.map b₀).symm_apply_apply, hF x i]
  · intro t
    exact (F.map b₀).apply_symm_apply t

end IncreasingRealFamily

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product

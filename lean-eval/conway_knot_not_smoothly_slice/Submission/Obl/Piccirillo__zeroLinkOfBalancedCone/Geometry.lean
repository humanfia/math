import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Chain

/-! Barycentric coordinates and the alternating area form on a plane transverse to a line. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
noncomputable section

def mix (a b : Point) (s : ℚ) := (1-s) • a + s • b

def bary (a b c : Point) (u v w : ℚ) := u • a + v • b + w • c

theorem disk_weights {x a b c : Point} :
    x ∈ disk a b c ↔ ∃ u v w : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ x=bary a b c u v w := by
  constructor
  · intro hx
    rw [disk,convexHull_insert (Set.insert_nonempty _ _),convexHull_pair,mem_convexJoin] at hx
    obtain ⟨_,rfl,y,⟨v,w,hv,hw,hs,rfl⟩,u,t,hu,ht,hus,rfl⟩ := hx
    exact ⟨u,t*v,t*w,hu,mul_nonneg ht hv,mul_nonneg ht hw,by nlinarith only [hs,hus,congrArg (t * ·) hs],
      by unfold bary; module⟩
  · rintro ⟨u,v,w,hu,hv,hw,hs,rfl⟩
    apply mem_convexHull_of_exists_fintype ![u,v,w] ![a,b,c]
    · intro i; fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three]
    · intro i; fin_cases i <;> simp
    · simp [Fin.sum_univ_three,bary]

theorem disk_subset {U : Set Point} (hU : Convex ℚ U) {a b c : Point}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : disk a b c ⊆ U :=
  convexHull_min (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) hU

/-- The oriented area form after projection along the direction d. -/
def area (d : Point) : Point →ₗ[ℚ] Point →ₗ[ℚ] ℚ :=
  (crossProduct (R := ℚ)).compr₂ (LinearMap.applyₗ (R := ℚ) d ∘ₗ
    (dotProductBilin (m := Fin 3) (R := ℚ) (S := ℚ) (A := ℚ)))

theorem area_eq (d a b : Point) : area d a b = triple a b d := by
  change (crossProduct a b) ⬝ᵥ d = _
  simp [cross_apply,dotProduct,Fin.sum_univ_three,triple]
  ring

theorem area_swap (d a b : Point) : area d b a = -area d a b := by
  simp only [area_eq,triple]; ring

theorem area_self (d a : Point) : area d a a = 0 := by linarith only [area_swap d a a]

theorem area_dir (d a : Point) : area d a d = 0 := by simp only [area_eq,triple]; ring

def Positive (d x a b c : Point) : Prop :=
  0 < area d (a-x) (b-x) ∧ 0 < area d (b-x) (c-x) ∧ 0 < area d (c-x) (a-x)

theorem positive_weights {d x a b c : Point} {u v w : ℚ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hs : u+v+w=1) (hx : x = bary a b c u v w)
    (hd : 0 < area d (b-a) (c-a)) : Positive d x a b c := by
  have hx' : x = a + v • (b-a) + w • (c-a) := by
    rw [hx,show u=1-v-w by linarith]
    unfold bary
    module
  have ha : a-x = (-v) • (b-a) + (-w) • (c-a) := by rw [hx']; module
  have hb : b-x = (1-v) • (b-a) + (-w) • (c-a) := by rw [hx']; module
  have hc : c-x = (-v) • (b-a) + (1-w) • (c-a) := by rw [hx']; module
  unfold Positive
  rw [ha,hb,hc]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    area_self,area_swap d (b-a) (c-a)]
  constructor
  · nlinarith only [mul_pos hw hd]
  constructor
  · nlinarith only [mul_pos hu hd,congrArg (· * area d (b-a) (c-a)) hs]
  · nlinarith only [mul_pos hv hd]

def axis (x d : Point) : Set Point := {z | ∃ t : ℚ, z = x + t • d}

def sideForm (x d u : Point) : Point →ᵃ[ℚ] ℚ :=
  (area d u).toAffineMap.comp ((AffineEquiv.vaddConst ℚ (-x)).toAffineMap)

theorem sideForm_apply (x d u z : Point) : sideForm x d u z = area d u (z-x) := by
  change area d u (_ + _) = _
  congr 1
  abel

theorem side_axis {x d z : Point} (hz : z ∈ axis x d) (u : Point) :
    sideForm x d u z = 0 := by
  obtain ⟨t,rfl⟩ := hz
  simp [sideForm_apply,area_dir]

theorem shifted_mem {U : Set Point} (hU : IsOpen U) {x : Point} (hx : x ∈ U) (v : Point) :
    ∀ᶠ r : ℚ in nhds 0, x + r • v ∈ U := by
  have ht : Continuous (fun r : ℚ => x + r • v) := by fun_prop
  exact ht.continuousAt (x := 0) (hU.mem_nhds (by simpa using hx))

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

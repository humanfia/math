-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceStack.lean.
import Submission.Lib.CylinderReflection.CylinderStrips

open Set
open Submission.Lib.CylinderReflection.CylinderStrips

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

namespace TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- Translate a slab along the longitudinal coordinate. -/
def shift (r : ℝ) : V × ℝ ≃ₜ V × ℝ :=
  (Homeomorph.refl V).prodCongr (Homeomorph.addLeft r)

theorem shift_apply (r : ℝ) (x : V × ℝ) : shift r x = (x.1,r+x.2) := rfl

theorem shift_shift (r s : ℝ) (x : V × ℝ) : shift r (shift s x) = shift (r+s) x := by
  simp only [shift_apply,add_assoc]

private theorem place_id (n : ℤ) (p : V × unitInterval) :
    place (Homeomorph.refl V) n p = shift (n:ℝ) (p.1,(p.2:ℝ)) := by
  simp only [place,show Homeomorph.refl V = (1 : V ≃ₜ V) from rfl,one_zpow,ContinuousMap.coe_mk]
  rfl

private theorem paste_forward (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x) :
    ∃ F : C(V × ℝ,V × ℝ), (∀ n : ℤ, ∀ x : V × ℝ, x.2 ∈ Icc (0:ℝ) 1 →
      F (shift (n:ℝ) x) = if 0 ≤ n then shift (n:ℝ) (u x) else shift (n:ℝ) x) := by
  let embed : C(V × unitInterval,V × ℝ) := ⟨fun p => (p.1,p.2.val), by fun_prop⟩
  let block (n : ℤ) : C(V × unitInterval,V × ℝ) :=
    (⟨shift (n:ℝ),(shift (V := V) (n:ℝ)).continuous⟩ : C(V × ℝ,V × ℝ)).comp
      ((if 0 ≤ n then (⟨u,u.continuous⟩ : C(V × ℝ,V × ℝ)) else ContinuousMap.id _).comp embed)
  have edge (n : ℤ) (x : V) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      block n (x,t) = (x,(n:ℝ)+(t:ℝ)) := by
    have fix : u (x,(t:ℝ)) = (x,(t:ℝ)) := off _ (by rcases ht with rfl | rfl <;> simp)
    by_cases hn : 0 ≤ n <;> simp [block,embed,hn,fix,shift_apply]
  obtain ⟨F,eq⟩ := paste (Homeomorph.refl V) block (fun n x => by
    change block (n+1) (x,0) = block n (x,1)
    rw [edge (n+1) x 0 (Or.inl rfl),edge n x 1 (Or.inr rfl)]
    simp)
  refine ⟨F,fun n x hx => ?_⟩
  obtain ⟨y,t⟩ := x
  let z : unitInterval := ⟨t,hx⟩
  have atZ := eq n (y,z)
  rw [place_id] at atZ
  by_cases hn : 0 ≤ n <;> simpa [block,embed,hn,z] using atZ

private theorem symm_off (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x) :
    ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u.symm x = x := fun x hx => u.symm_apply_eq.mpr (off x hx).symm

private theorem into_slab (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x)
    (x : V × ℝ) (hx : x.2 ∈ Icc (0:ℝ) 1) : (u x).2 ∈ Icc (0:ℝ) 1 := by
  by_contra h
  have same := u.injective (off (u x) (fun hh => h (Ioo_subset_Icc_self hh)))
  exact h (same.symm ▸ hx)

/-- Copy one ambient motion into each nonnegative unit slab, starting with
the original motion. Every point of the negative half-space remains fixed. -/
theorem repeat_forward (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x) :
    ∃ U : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ≤ 0 → U x = x) ∧
      ∀ (n : ℕ) (x : V × ℝ), x.2 ∈ Icc (0:ℝ) 1 → U (shift (n:ℝ) x) = shift (n:ℝ) (u x) := by
  obtain ⟨F,eq⟩ := paste_forward u off
  obtain ⟨G,inv⟩ := paste_forward u.symm (symm_off u off)
  have comp (v : V × ℝ ≃ₜ V × ℝ) (fix : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → v x = x)
      (f g : C(V × ℝ,V × ℝ))
      (df : ∀ n : ℤ, ∀ x : V × ℝ, x.2 ∈ Icc (0:ℝ) 1 →
        f (shift (n:ℝ) x) = if 0 ≤ n then shift (n:ℝ) (v x) else shift (n:ℝ) x)
      (dg : ∀ n : ℤ, ∀ x : V × ℝ, x.2 ∈ Icc (0:ℝ) 1 →
        g (shift (n:ℝ) x) = if 0 ≤ n then shift (n:ℝ) (v.symm x) else shift (n:ℝ) x) :
      Function.LeftInverse g f := by
    intro z
    obtain ⟨n,p,rfl⟩ := covers (Homeomorph.refl V) z
    rw [place_id,df _ _ p.2.property]
    by_cases hn : 0 ≤ n
    · rw [ite_eq_left hn,dg n _ (into_slab v fix (p.1,(p.2:ℝ)) p.2.property),ite_eq_left hn,v.symm_apply_apply]
    · rw [ite_eq_right hn,dg n (p.1,(p.2:ℝ)) p.2.property,ite_eq_right hn]
  let U : V × ℝ ≃ₜ V × ℝ :=
    ⟨⟨F,G,comp u off F G eq inv,comp u.symm (symm_off u off) G F inv eq⟩,F.continuous,G.continuous⟩
  refine ⟨U,fun x hx => ?_,fun n x hx => ?_⟩
  · obtain ⟨n,p,rfl⟩ := covers (Homeomorph.refl V) x
    rw [place_id] at hx ⊢
    change (n:ℝ)+(p.2:ℝ) ≤ 0 at hx
    change F _ = _
    rw [eq _ _ p.2.property]
    split_ifs with hn
    · have hpos : (0:ℝ) ≤ n := by exact_mod_cast hn
      have pt : (p.2:ℝ) = 0 := by linarith [p.2.property.1]
      rw [off _ (by simp [pt])]
    · rfl
  · change F _ = _
    simpa using eq (n:ℤ) x hx

private theorem shift_zero (x : V × ℝ) : shift 0 x = x := by
  simp [shift_apply]

/-- If a two-piece trace and its cyclic permutation separately extend to
ambient motions in a slab, then the first piece alone extends. The resulting
map agrees pointwise with the identity on both exterior parts of the line. -/
theorem cancel_alternating (m : V) (u v : V × ℝ ≃ₜ V × ℝ)
    (offU : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x)
    (offV : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → v x = x)
    (front : ∀ t ∈ Icc (0:ℝ) (1/2), shift (1/2) (v (m,t)) = u (m,1/2+t))
    (back : ∀ t ∈ Icc (0:ℝ) (1/2), v (m,1/2+t) = shift (1/2) (u (m,t)))
    (low : ∀ t ∈ Icc (0:ℝ) (1/2), (u (m,t)).2 ≤ 1/2) :
    ∃ W : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ≤ 0 → W x = x) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2), W (m,t) = u (m,t)) ∧
      ∀ t : ℝ, 1/2 ≤ t → W (m,t) = (m,t) := by
  obtain ⟨U,belowU,blocksU⟩ := repeat_forward u offU
  obtain ⟨V',belowV,blocksV⟩ := repeat_forward v offV
  let H := ((shift (-1/2)).trans V').trans (shift (1/2))
  have belowH (x : V × ℝ) (hx : x.2 ≤ 1/2) : H x = x := by
    change shift (1/2) (V' (shift (-1/2) x)) = x
    rw [belowV _ (by change -1/2+x.2 ≤ 0; linarith),shift_shift]
    norm_num [shift_zero]
  have blockH (n : ℕ) (z : V × ℝ) (hz : z.2 ∈ Icc (0:ℝ) 1) :
      H (shift ((n:ℝ)+1/2) z) = shift ((n:ℝ)+1/2) (v z) := by
    change shift (1/2) (V' (shift (-1/2) (shift ((n:ℝ)+1/2) z))) = _
    rw [shift_shift,show (-1:ℝ)/2+((n:ℝ)+1/2) = n by ring,blocksV n z hz,shift_shift,add_comm]
  have agree (t : ℝ) (ht : 1/2 ≤ t) : U (m,t) = H (m,t) := by
    let n := ⌊t-1/2⌋₊
    let s := t-1/2-(n:ℝ)
    have hl : 0 ≤ s := by
      dsimp [s,n]
      linarith [Nat.floor_le (show 0 ≤ t-1/2 by linarith)]
    have hr : s < 1 := by
      dsimp [s,n]
      linarith [Nat.lt_floor_add_one (t-1/2)]
    have ts : t = (n:ℝ)+1/2+s := by dsimp [s]; ring
    have hH : H (m,t) = shift ((n:ℝ)+1/2) (v (m,s)) := by
      convert blockH n (m,s) ⟨hl,hr.le⟩ using 1
      rw [shift_apply,← ts]
    rw [hH]
    by_cases hs : s ≤ 1/2
    · have hz : (1:ℝ)/2+s ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
      calc
        U (m,t) = U (shift (n:ℝ) (m,1/2+s)) := by rw [shift_apply]; congr 2; linarith
        _ = shift (n:ℝ) (u (m,1/2+s)) := blocksU n _ hz
        _ = _ := by rw [← front s ⟨hl,hs⟩,shift_shift]
    · let q := s-1/2
      have hq : q ∈ Icc (0:ℝ) (1/2) := ⟨by dsimp [q]; linarith,by dsimp [q]; linarith⟩
      have split : s = 1/2+q := by dsimp [q]; ring
      calc
        U (m,t) = U (shift ((n+1:ℕ):ℝ) (m,q)) := by
          rw [shift_apply]; push_cast; congr 2; linarith
        _ = shift ((n+1:ℕ):ℝ) (u (m,q)) := blocksU (n+1) _ ⟨hq.1,by linarith [hq.2]⟩
        _ = _ := by rw [split,back q hq,shift_shift]; push_cast; rw [show ((n:ℝ)+1/2)+1/2 = n+1 by ring]
  refine ⟨U.trans H.symm,fun x hx => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · exact H.symm_apply_eq.mpr ((belowU x hx).trans (belowH x (by linarith)).symm)
  · apply H.symm_apply_eq.mpr
    change U (m,t) = H (u (m,t))
    rw [belowH _ (low t ht)]
    have eq := blocksU 0 (m,t) ⟨ht.1,by linarith [ht.2]⟩
    simpa only [Nat.cast_zero,shift_zero] using eq
  · exact H.symm_apply_eq.mpr (agree t ht)

end TraceStack

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

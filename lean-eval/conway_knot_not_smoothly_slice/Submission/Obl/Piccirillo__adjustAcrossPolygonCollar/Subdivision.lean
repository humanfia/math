import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Pieces

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands

noncomputable section
variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

abbrev side (a b : E) := segment ℚ a b
abbrev tri (a b c : E) := convexHull ℚ ({a,b,c} : Set E)

theorem tri_subset {a b c : E} {U : Set E} (hU : Convex ℚ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : tri a b c ⊆ U :=
  convexHull_min (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha ⟨hb,hc⟩) hU

theorem vertices_mem (a b c : E) : a ∈ tri a b c ∧ b ∈ tri a b c ∧ c ∈ tri a b c := by
  simpa only [insert_subset_iff,singleton_subset_iff] using
    (subset_convexHull ℚ ({a,b,c} : Set E))

def OneSide (L : E →ᵃ[ℚ] ℚ) (S : Set E) :=
  S ⊆ L ⁻¹' Ici 0 ∨ S ⊆ L ⁻¹' Iic 0

theorem OneSide.hull {L : E →ᵃ[ℚ] ℚ} {S : Set E} (h : OneSide L S) :
    OneSide L (convexHull ℚ S) :=
  h.imp (fun e => convexHull_min e ((convex_Ici _).affine_preimage L))
    (fun e => convexHull_min e ((convex_Iic _).affine_preimage L))

private theorem split_at_zero (L : E →ᵃ[ℚ] ℚ) {a b : E} (hn : L a < 0) (hp : 0 < L b) :
    ∃ z ∈ openSegment ℚ a b, L z = 0 := by
  let t := -L a / (L b-L a)
  have pos : 0 < L b-L a := by linarith
  refine ⟨lineMap a b t,lineMap_mem_openSegment _ _ _ ⟨div_pos (neg_pos.mpr hn) pos,
    (div_lt_one pos).mpr (by linarith)⟩,?_⟩
  rw [apply_lineMap,lineMap_apply_ring]
  dsimp [t]
  field_simp [pos.ne']
  ring

private theorem cut_one (P : Set E → Prop)
    (cut : ∀ a b c z : E, z ∈ openSegment ℚ a b → P {a,z,c} → P {z,b,c} → P {a,b,c})
    {U : Set E} (hu : Convex ℚ U) (L : E →ᵃ[ℚ] ℚ)
    (leaf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, OneSide L {a,b,c} → P {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, P {a,b,c} := by
  classical
  -- Both children have fewer vertices strictly off the cutting line.
  let w (a : E) : ℕ := if L a = 0 then 0 else 1
  suffices H : ∀ n : ℕ, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, w a+w b+w c ≤ n → P {a,b,c} by
    exact fun a ha b hb c hc => H _ a ha b hb c hc le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have cross {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
        (hn : L a < 0) (hp : 0 < L b) (bound : w a+w b+w c ≤ n) : P {a,b,c} := by
      obtain ⟨z,hz,ez⟩ := split_at_zero L hn hp
      have hz' := hu.segment_subset ha hb (openSegment_subset_segment ℚ _ _ hz)
      have wa : w a = 1 := by simp [w,hn.ne]
      have wb : w b = 1 := by simp [w,hp.ne']
      have wz : w z = 0 := by simp [w,ez]
      exact cut a b c z hz (ih _ (by omega) a ha z hz' c hc (le_refl (w a+w z+w c)))
        (ih _ (by omega) z hz' b hb c hc (le_refl (w z+w b+w c)))
    intro a ha b hb c hc bound
    by_cases nonneg : ∀ x ∈ ({a,b,c} : Set E), 0 ≤ L x
    · exact leaf _ ha _ hb _ hc (.inl (fun _ h => nonneg _ h))
    by_cases nonpos : ∀ x ∈ ({a,b,c} : Set E), L x ≤ 0
    · exact leaf _ ha _ hb _ hc (.inr (fun _ h => nonpos _ h))
    push Not at nonneg nonpos
    obtain ⟨x,hx,hn⟩ := nonneg
    obtain ⟨y,hy,hp⟩ := nonpos
    have perm {a b c d e f : E} (hp : P {a,b,c})
        (he : ∀ z : E, (z = a ∨ z = b ∨ z = c) ↔ (z = d ∨ z = e ∨ z = f)) : P {d,e,f} :=
      (Set.ext he : ({a,b,c} : Set E) = {d,e,f}) ▸ hp
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    all_goals first
      | exact False.elim (hn.not_ge hp.le)
      | solve
        | exact perm (cross ha hb hc hn hp (by omega)) (by intro; tauto)
        | exact perm (cross ha hc hb hn hp (by omega)) (by intro; tauto)
        | exact perm (cross hb ha hc hn hp (by omega)) (by intro; tauto)
        | exact perm (cross hb hc ha hn hp (by omega)) (by intro; tauto)
        | exact perm (cross hc ha hb hn hp (by omega)) (by intro; tauto)
        | exact perm (cross hc hb ha hn hp (by omega)) (by intro; tauto)

private theorem cut_all (P : Set E → Prop)
    (cut : ∀ a b c z : E, z ∈ openSegment ℚ a b → P {a,z,c} → P {z,b,c} → P {a,b,c})
    (W : Walls E) {U : Set E} (hu : Convex ℚ U)
    (leaf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, (∀ L ∈ W, OneSide L {a,b,c}) → P {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, P {a,b,c} := by
  classical
  induction W using Finset.induction generalizing U with
  | empty => exact fun a ha b hb c hc => leaf a ha b hb c hc (by simp)
  | insert L W hL ih =>
    apply cut_one P cut hu L
    intro a ha b hb c hc hs
    have sub := tri_subset hu ha hb hc
    apply ih (convex_convexHull ℚ ({a,b,c} : Set E)) _ _ (vertices_mem a b c).1
      _ (vertices_mem a b c).2.1 _ (vertices_mem a b c).2.2
    intro x hx y hy z hz signs
    apply leaf _ (sub hx) _ (sub hy) _ (sub hz)
    intro M hm
    rcases Finset.mem_insert.mp hm with rfl|h
    · have incl : ({x,y,z} : Set E) ⊆ tri a b c := by rintro q (rfl|rfl|rfl) <;> assumption
      exact hs.hull.imp (incl.trans ·) (incl.trans ·)
    · exact signs _ h

theorem PiecewiseOn.triangle_induction {f : E → F} {U : Set E}
    (hf : PiecewiseOn f U) (hu : Convex ℚ U) (P : Set E → Prop)
    (leaf : ∀ a b c : E, tri a b c ⊆ U → ∀ A : E →ᵃ[ℚ] F, EqOn f A (tri a b c) → P {a,b,c})
    (cut : ∀ a b c z : E, z ∈ openSegment ℚ a b → P {a,z,c} → P {z,b,c} → P {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, P {a,b,c} := by
  classical
  obtain ⟨ps,hps⟩ := hf
  apply cut_all P cut (ps.biUnion Prod.fst) hu
  intro a ha b hb c hc signs
  let o := lineMap (lineMap a b (1/2 : ℚ)) c (1/3 : ℚ)
  have ho : o ∈ U := hu.segment_subset (hu.segment_subset ha hb
    (lineMap_mem_segment ℚ _ _ (by norm_num))) hc (lineMap_mem_segment ℚ _ _ (by norm_num))
  obtain ⟨p,hp,hin,he⟩ := hps o ho
  have sub := tri_subset hu ha hb hc
  apply leaf a b c sub p.2 (he.mono (subset_inter sub ?_))
  intro x hx L hL
  rcases (signs L (Finset.mem_biUnion.mpr ⟨p,hp,hL⟩)) with hn|hn
  · exact convexHull_min hn ((convex_Ici _).affine_preimage L) hx
  · have h := hin L hL
    change 0 ≤ L (lineMap (lineMap a b (1/2 : ℚ)) c (1/3 : ℚ)) at h
    simp only [apply_lineMap,lineMap_apply_ring] at h
    obtain ⟨e₁,e₂,e₃⟩ : L a ≤ 0 ∧ L b ≤ 0 ∧ L c ≤ 0 :=
      ⟨hn (by simp),hn (by simp),hn (by simp)⟩
    apply tri_subset ((convex_Ici (𝕜 := ℚ) (0 : ℚ)).affine_preimage L) _ _ _ hx
    all_goals simp only [mem_preimage,mem_Ici]; linarith

theorem PiecewiseOn.segment_induction {f : E → F} {U : Set E}
    (hf : PiecewiseOn f U) (hu : Convex ℚ U) (P : E → E → Prop)
    (leaf : ∀ a b : E, side a b ⊆ U → ∀ A : E →ᵃ[ℚ] F, EqOn f A (side a b) → P a b)
    (cut : ∀ a b z : E, z ∈ openSegment ℚ a b → P a z → P z b → P a b) :
    ∀ a ∈ U, ∀ b ∈ U, P a b := by
  let Q (V : Set E) := ∀ x ∈ V, ∀ y ∈ V, P x y
  have base (a b c : E) (sub : tri a b c ⊆ U) (A : E →ᵃ[ℚ] F)
      (he : EqOn f A (tri a b c)) : Q {a,b,c} := by
    intro x hx y hy
    have s := (convex_convexHull ℚ ({a,b,c} : Set E)).segment_subset
      (subset_convexHull ℚ _ hx) (subset_convexHull ℚ _ hy)
    exact leaf x y (s.trans sub) A (he.mono s)
  have split (a b c z : E) (hz : z ∈ openSegment ℚ a b) (l : Q {a,z,c}) (r : Q {z,b,c}) :
      Q {a,b,c} := by
    have fwd := cut a b z hz (l _ (by simp) _ (by simp)) (r _ (by simp) _ (by simp))
    have rev := cut b a z (openSegment_symm ℚ a b ▸ hz)
      (r _ (by simp) _ (by simp)) (l _ (by simp) _ (by simp))
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl)
    all_goals first | exact fwd | exact rev | solve | apply l <;> simp | apply r <;> simp
  intro a ha b hb
  exact hf.triangle_induction hu Q base split a ha b hb b hb a (by simp) b (by simp)

end
end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

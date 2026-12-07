import Submission.Obl.E197__sparse_transition_marks_from_affine_tests.RankOrder

namespace Submission.Obl.E197__sparse_transition_marks_from_affine_tests.Tests

open Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

noncomputable section
variable (X : Tests)

/-- One endpoint role. The clean midpoint and its reflected reference bound
the endpoint rank on the side required for this role. -/
theorem reference_bound {s u : ℤ} {t : Site} (ht : X.D.AtLevel s t)
    (hu : (u : ZMod X.D.modulus) = (X.D.centre t : ZMod X.D.modulus))
    (c source : Bool) (l : ZMod X.D.modulus) (hl : l ∈ X.D.residues t)
    (hf : 2*l - (X.D.centre t : ZMod X.D.modulus) ∈ X.D.residues t)
    (horder : let W := X.D.window (2*l - (X.D.centre t : ZMod X.D.modulus)) c
      if source then Before W (X.D.window l c) else Before (X.D.window l c) W) :
    X.Certifies 4 (fun j i => colour X.e (X.D.form s u i) = c →
      ∃ r ∈ X.D.window l c, if source then X.rank j c (X.D.form s u i) ≤ r
        else r ≤ X.rank j c (X.D.form s u i)) := by
  let v : ℤ := l.cast
  let w := 2 * v - u
  have hv : (v : ZMod X.D.modulus) = l := ZMod.intCast_zmod_cast _
  have hw : (w : ZMod X.D.modulus) = 2*l - (X.D.centre t : ZMod X.D.modulus) := by
    simp [w, hv, hu]
  filter_upwards [X.eventually_lo_lt_hi, X.clean_form v ht (hv ▸ hl),
    X.clean_form w ht (hw ▸ hf), X.eventually_form_gt s u 0 (X.pos_of_level ht)] with j hlt hm hfar hp
  obtain ⟨E, hE, cleanM⟩ := hm
  obtain ⟨F, hF, cleanF⟩ := hfar
  refine ⟨E ∪ F, (fraction_union_le hlt E F).trans (by norm_num; linarith), ?_⟩
  intro i hi pairs cx
  let b : Bool := if s = 2 then !c else c
  obtain ⟨k, hk, hf', hkE, hfF, ck, cf⟩ := pairs b
  let x := X.D.form s u i
  let y := X.D.form s v k
  let z := X.D.form s w (2*k-i)
  have hx : 0 < x := hp i hi
  obtain ⟨hy, cy, ry⟩ := cleanM k hk (fun h => hkE (Or.inl h))
  obtain ⟨hz, cz, rz⟩ := cleanF (2*k-i) hf' (fun h => hfF (Or.inr h))
  have flip : (if s = 2 then !b else b) = c := by by_cases hs : s = 2 <;> simp [b, hs]
  rw [ck, flip] at cy
  rw [cf, flip] at cz
  rw [cy, hv] at ry
  rw [cz, hw] at rz
  have hap : x + z = y + y := by dsimp [x, y, z, w, Cells.form]; ring
  refine ⟨X.rank j c y, ry, ?_⟩
  cases source with
  | false =>
    have hlt' : X.rank j c y < X.rank j c z := horder _ ry _ rz
    exact le_of_not_gt fun h => X.not_rank_between j hx hy hz cx cy cz hap h hlt'
  | true =>
    have hlt' : X.rank j c z < X.rank j c y := horder _ rz _ ry
    exact le_of_not_gt fun h => X.not_rank_between j hz hy hx cz cy cx (by rw [add_comm z, hap]) hlt' h

/-- A fixed anchor of the tested colour forces a colour flip on a tested
edge. Only the references have to satisfy the rank and colour tests. -/
theorem reflection_flip {s s' u v a : ℤ} {t t' : Site} {c : Bool}
    (edge : Edge X.D.opposed t t' c) (ht : X.D.AtLevel s t) (ht' : X.D.AtLevel s' t')
    (hu : (u : ZMod X.D.modulus) = (X.D.centre t : ZMod X.D.modulus))
    (hv : (v : ZMod X.D.modulus) = (X.D.centre t' : ZMod X.D.modulus))
    (hs : s' = 2*s) (ha : a + v = u + u) (apos : 0 < a) (ca : colour X.e a = c) :
    X.Certifies 8 (fun _ i => colour X.e (X.D.form s u i) = c →
      colour X.e (X.D.form s' v i) = !c) := by
  obtain ⟨⟨l, hl, hf, hord⟩, ⟨l', hl', hf', hord'⟩⟩ := X.D.references t t' c edge
  have source := X.reference_bound ht hu c true l hl hf hord
  have target := X.reference_bound ht' hv c false l' hl' hf' hord'
  filter_upwards [source.and target,
    X.eventually_index_gt s u (X.pos_of_level ht) c (X.index c a),
    X.eventually_form_gt s u 0 (X.pos_of_level ht),
    X.eventually_form_gt s' v 0 (X.pos_of_level ht')] with j hm hprev hpos hpos'
  obtain ⟨E, hE, h⟩ := hm
  refine ⟨E, hE, ?_⟩
  intro i hi pairs cx
  apply Bool.eq_not_iff.mpr
  intro cy
  obtain ⟨sourceBound, targetBound⟩ := h i hi pairs
  obtain ⟨r, hr, hxr⟩ := sourceBound cx
  obtain ⟨r', hr', hry⟩ := targetBound cy
  have hrr := X.D.ordered t t' c edge l hl l' hl' r hr r' hr'
  have hxy : X.rank j c (X.D.form s u i) < X.rank j c (X.D.form s' v i) :=
    (lt_of_le_of_lt hxr hrr).trans_le hry
  apply X.not_index_between apos (hpos i hi) (hpos' i hi) ca cx cy _ (hprev i hi cx)
    ((X.rank_strictMono j c).lt_iff_lt.mp hxy)
  unfold Cells.form
  rw [hs]
  linarith only [ha]

end
end Submission.Obl.E197__sparse_transition_marks_from_affine_tests.Tests

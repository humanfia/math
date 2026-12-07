import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Turns
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Neighborhood

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (half simple_edges)
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (Classes)

noncomputable section

variable {a b : Point} {F : Frame a b} {U Q : Set Point}

def remainder (a b W : Point) (l : Loop) :=
  chain (b+W) (l.map (·+W)) (a+W)

theorem remainder_locus (a b W : Point) (l : Loop) :
    carrier (remainder a b W l) = (·+W) '' carrier (chain b l a) := by
  rw [remainder,chain_map (·+W) b a l,carrier_translate]

def rimLoop (l : Loop) (S : Strip F U 0 1 R₀ R₀) : Loop :=
  (b+F.W) :: (l.map (·+F.W) ++ (a+F.W) :: S.mid)

theorem rim_edges (l : Loop) (S : Strip F U 0 1 R₀ R₀) :
    edges (rimLoop l S) = remainder a b F.W l ++ chain (F.pt 0 R₀) S.mid (F.pt 1 R₀) := by
  simp only [rimLoop,edges_cons,chain_join,remainder,F.pt_first,lineMap_apply_zero,lineMap_apply_one]

theorem straight_edges (F : Frame a b) (l : Loop) :
    edges ((closedLoop a b l).map (·+F.W)) =
      remainder a b F.W l ++ [(F.pt 0 R₀,F.pt 1 R₀)] := by
  simp [closedLoop,edges_cons,chain_join,remainder,F.pt_first,chain]

theorem value_rim (l : Loop) (S : Strip F U 0 1 R₀ R₀) :
    value Q (edges (rimLoop l S)) =
      value Q (edges ((closedLoop a b l).map (·+F.W))) + changeClass S Q := by
  rw [rim_edges,straight_edges,value_append,value_append]
  unfold changeClass chord
  change _ = (_ + value Q [(F.pt 0 R₀,F.pt 1 R₀)]) + _
  simp only [value,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero]
  abel

private theorem half_station (K : Point →ᵃ[ℚ] ℚ) {e : Edge} (he : K e.1 < K e.2)
    {z : Point} (hz : z ∈ half e) : K e.1 ≤ K z ∧ K z < K e.2 := by
  obtain ⟨t,ht,rfl⟩ := hz
  rw [K.apply_lineMap,lineMap_apply_module]
  simp only [smul_eq_mul]
  exact ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr he.le)],
    by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr he)]⟩

/-- Increasing station makes all half-open edges of the substituted path disjoint. -/
private theorem chain_increases (K : Point →ᵃ[ℚ] ℚ) (a b : Point) (l : Loop)
    (inc : ∀ e ∈ chain a l b, K e.1 < K e.2) :
    K a < K b ∧ (∀ e ∈ chain a l b, K a ≤ K e.1 ∧ K e.2 ≤ K b) ∧
      (chain a l b).Pairwise (fun e f => Disjoint (half e) (half f)) := by
  induction l generalizing a with
  | nil => simpa [chain] using inc
  | cons c l ih =>
    have ac : K a < K c := inc _ (List.mem_cons_self ..)
    obtain ⟨cb,bounds,pairs⟩ := ih c (fun e he => inc e (List.mem_cons_of_mem _ he))
    refine ⟨ac.trans cb,?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨le_rfl,cb.le⟩
      · exact ⟨ac.le.trans (bounds e he).1,(bounds e he).2⟩
    · intro e he
      refine disjoint_left.mpr fun z hz hz' => ?_
      have h₁ := half_station K (e := (a,c)) ac hz
      have h₂ := half_station K (inc e (List.mem_cons_of_mem _ he)) hz'
      exact h₁.2.not_ge ((bounds e he).1.trans h₂.1)

theorem rim_simple (l : Loop) (hp : Simple (closedLoop a b l)) (S : Strip F U 0 1 R₀ R₀)
    (remote : Disjoint U (carrier (remainder a b F.W l))) : Simple (rimLoop l S) := by
  let es := remainder a b F.W l
  let A := F.pt 0 R₀
  let B := F.pt 1 R₀
  obtain ⟨_,ne,hs⟩ := simple_edges.mp (simple_translate hp F.W)
  rw [straight_edges] at ne hs
  obtain ⟨pairRemote,_,separate⟩ := List.pairwise_append.mp hs
  obtain ⟨_,bounds,pairs⟩ := chain_increases F.station A B S.mid S.incr
  apply simple_edges.mpr
  rw [rim_edges]
  refine ⟨?_,?_,List.pairwise_append.mpr ⟨pairRemote,pairs,?_⟩⟩
  · have hpLen := hp.1
    simp [closedLoop,rimLoop] at hpLen ⊢
    omega
  · intro e he
    rcases List.mem_append.mp he with he|he
    · exact ne _ (List.mem_append_left _ he)
    · exact ne_of_apply_ne F.station (S.incr e he).ne
  · intro e he f hf
    have away : Disjoint (half e) (half (A,B)) := separate e he _ (by simp [A,B])
    apply disjoint_left.mpr
    intro z ze zf
    have toSeg {f : Edge} (z' : z ∈ half f) : z ∈ segment ℚ f.1 f.2 := by
      obtain ⟨t,ht,rfl⟩ := z'
      exact segment_eq_image_lineMap (𝕜 := ℚ) f.1 f.2 ▸ ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
    have oldz : z ∈ carrier es := ⟨e,he,toSeg ze⟩
    have inRim : z ∈ carrier (chain A S.mid B) := ⟨f,hf,toSeg zf⟩
    obtain ⟨⟨t,h⟩,⟨ht,rfl : h=1⟩,heq⟩ := S.rim ▸ inRim
    have dom : (t,1) ∈ rect 0 1 := ⟨ht,zero_le_one,le_rfl⟩
    have ctl := (S.controlled _ dom).resolve_left (fun inside => disjoint_left.mp remote
      (heq ▸ inside) oldz)
    simp only [one_smul] at ctl
    have hK := half_station F.station (S.incr f hf) zf
    have Klt : F.station z < 1 := by
      simpa only [B,F.station_pt] using hK.2.trans_le (bounds f hf).2
    have teq : F.station z = t := heq ▸ S.station _ dom
    apply disjoint_left.mp away ze
    refine ⟨t,⟨ht.1,teq ▸ Klt⟩,?_⟩
    rw [show lineMap A B t = F.pt t R₀ by rw [F.pt_mix,lineMap_same]; simp [lineMap_apply_module]]
    exact ctl.symm.trans heq

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn

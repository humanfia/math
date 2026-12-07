-- Adapted from LOT o145, 3022beb4 at 3022beb42a1d, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/WalkChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors

/-- Both halves of each alternating step preserve any assignment constant on the arcs. -/
private theorem reached {n a b : ℕ} (ha : ∀ i : Fin n, mate a i < n)
    (hb : ∀ i : Fin n, mate b i < n) {γ : Type*} (c : Fin n → γ)
    (ca : ∀ i : Fin n, c ⟨mate a i,ha i⟩ = c i) (cb : ∀ i : Fin n, c ⟨mate b i,hb i⟩ = c i)
    (root : Fin n) (limit : ℕ) (i : Fin n) (seen : ℕ) (base : c i = c root)
    (prior : ∀ j : Fin n, seen.testBit j = true → c j = c root) :
    ∀ j : Fin n, (follow a b root limit i seen).testBit j = true → c j = c root := by
  induction limit generalizing i seen with
  | zero => exact prior
  | succ fuel ih =>
    let u : Fin n := ⟨mate a i,ha i⟩
    let v : Fin n := ⟨mate b u,hb u⟩
    have cu : c u = c root := (ca i).trans base
    have cv : c v = c root := (cb u).trans cu
    have enlarged (j : Fin n) (h : ((seen ||| (1 <<< i.val)) ||| (1 <<< u.val)).testBit j = true) :
        c j = c root := by
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow] at h
      rcases h with (hp | hp) | hp
      · exact prior j hp
      · have eq : i = j := Fin.ext (by simpa [eq_comm] using hp)
        simpa [←eq] using base
      · have eq : u = j := Fin.ext (by simpa [eq_comm] using hp)
        simpa [←eq] using cu
    simp only [follow]
    split
    · exact enlarged
    · exact ih v _ cv enlarged

/-- Check the given circle masks by walking each component from its least port. -/
def walkCheck (n a b : ℕ) (ps : List ℕ) : Bool :=
  let vo := ((List.range n).map (index ps id)).toArray
  let rep := (ps.map representative).toArray
  ((List.range ps.length).all fun j =>
    let mask := ps[j]?.getD 0
    let k := rep.getD j n
    (follow a b k n k 0 == mask) && decide (mask < 2^n) && decide (k < n) && (vo.getD k n == j) &&
      (List.range n).all fun i => mask.testBit i == (vo.getD i n == j)) &&
  (List.range n).all fun i =>
    let j := vo.getD i n
    decide (j < ps.length) && (vo.getD (mate a i) n == j) && (vo.getD (mate b i) n == j)



private structure MaskFacts (n a b : ℕ) (ps : List ℕ) (j : Fin ps.length) : Prop where
  walked : let k := representative (ps.get j); follow a b k n k 0 = ps.get j
  width : ps.get j < 2^n
  rep_lt : representative (ps.get j) < n
  index_rep : index ps id (representative (ps.get j)) = j.val
  bits : ∀ i : Fin n, (ps.get j).testBit i = (index ps id i == j.val)

theorem specification_of_walkCheck {n a b : ℕ} {ps : List ℕ}
    (ha : ∀ i : Fin n, mate a i < n) (hb : ∀ i : Fin n, mate b i < n)
    (h : walkCheck n a b ps = true) : Specification (edges n [a,b]) ps id := by
  let vo := ((List.range n).map (index ps id)).toArray
  let rep := (ps.map representative).toArray
  have io (k : ℕ) (hk : k < n) : vo.getD k n = index ps id k := by simp [vo,Array.getD,hk]
  have ir (j : Fin ps.length) : rep.getD j n = representative (ps.get j) := by
    simp [rep,Array.getD,j.isLt]
  obtain ⟨parts,sites⟩ := Bool.and_eq_true_iff.mp h
  have part (j : Fin ps.length) : MaskFacts n a b ps j := by
    have hj := List.all_eq_true.mp parts j.val (List.mem_range.mpr j.isLt)
    change ((((follow a b (rep.getD j n) n (rep.getD j n) 0 == ps[j.val]?.getD 0) &&
      decide (ps[j.val]?.getD 0 < 2^n)) && decide (rep.getD j n < n)) &&
      (vo.getD (rep.getD j n) n == j.val)) &&
      (List.range n).all (fun i => (ps[j.val]?.getD 0).testBit i == (vo.getD i n == j.val)) = true at hj
    simp only [ir,List.getElem?_eq_getElem j.isLt,Option.getD_some,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq,and_assoc] at hj
    obtain ⟨walk,wd,bd,own,bits⟩ := hj
    refine ⟨walk,wd,bd,(io _ bd).symm.trans own,fun i => ?_⟩
    exact (beq_iff_eq.mp (List.all_eq_true.mp bits i.val (List.mem_range.mpr i.isLt))).trans
      (congrArg (fun k => k == j.val) (io _ i.isLt))
  have site (i : Fin n) : index ps id i < ps.length ∧
      index ps id (mate a i) = index ps id i ∧ index ps id (mate b i) = index ps id i := by
    have hi := List.all_eq_true.mp sites i.val (List.mem_range.mpr i.isLt)
    change ((decide (vo.getD i n < ps.length) && (vo.getD (mate a i) n == vo.getD i n)) &&
      (vo.getD (mate b i) n == vo.getD i n)) = true at hi
    simpa only [io i i.isLt,io _ (ha i),io _ (hb i),Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq,and_assoc] using hi
  refine ⟨fun j => (part j).width,fun i => (site i).1,fun j => (part j).rep_lt,
    fun j => (part j).index_rep,?_,?_,?_⟩
  · intro i j
    exact (Bool.eq_iff_iff.mp ((part j).bits i)).trans beq_iff_eq
  · refine List.all_eq_true.mpr fun e he => ?_
    obtain ⟨m,hm,u⟩ := List.mem_flatMap.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl
    · simpa [partner,Nat.mod_eq_of_lt (ha i)] using (site i).2.1.symm
    · simpa [partner,Nat.mod_eq_of_lt (hb i)] using (site i).2.2.symm
  · intro i
    let es := edges n [a,b]
    let c (v : Fin n) := (roots es).getD v v
    have ce : Constant (roots es) c := fun _ _ eq => eq
    have step (m : ℕ) (hm : m ∈ [a,b]) (bd : ∀ v : Fin n, mate m v < n) (v : Fin n) :
        c ⟨mate m v,bd v⟩ = c v := by
      have mem : (v,partner m v) ∈ es :=
        List.mem_flatMap.mpr ⟨m,hm,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩⟩
      simpa [partner,Nat.mod_eq_of_lt (bd v)] using ((constant_roots es c).mp ce _ mem).symm
    let j : Fin ps.length := ⟨_,(site i).1⟩
    let r : Fin n := ⟨_,(part j).rep_lt⟩
    have visited := reached ha hb c (step a (by simp) ha) (step b (by simp) hb)
      r n r 0 rfl (by simp) i
    change c i = c r
    apply visited
    change (follow a b (representative (ps.get j)) n (representative (ps.get j)) 0).testBit i = true
    rw [(part j).walked,(part j).bits i]
    exact beq_self_eq_true _

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors

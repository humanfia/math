import Submission.Obl.br3_forced_root_gap_rate_improvement.Model
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Model
import Submission.Lib.BR3PacketCredit.FaithfulTransport

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- The window class, imported from the accepted moving-analysis model. -/
abbrev WindowClass := Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Window

/-- The moving-analysis conclusion of accepted o138 is our analytic premise. -/
abbrev MovingCoherence : Prop :=
  Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.MovingAnalysis

/-- The positive-transport premise already has an accepted library interface. -/
abbrev PositiveTransport : Prop := Submission.Lib.BR3PacketCredit.PositiveTransport


/-- The same transport premise with pairs of rectangle predicates, as frozen. -/
def RawPositiveTransport : Prop :=
  let F := Fin
  let ℒ := Real.log
  let Ψ := fun (r z : ℂ) b a (v : ℂ) => |((v-z)*r).re| ≤ b ∧ |((v-z)*r).im| ≤ a
  (∀γ κ K τ D,0<γ→γ<1→0<κ→0<τ→τ≤K→1≤D→∃e₀,0<e₀∧∀e,0<e→e< min e₀ 1→∀t L,τ≤t→t≤L→L≤K→∀n m (p:F n→F m→ℝ) (μ:_→ℝ) (ν:_→ℝ) (V A:_→ℂ) (b a c:_→ℝ) (r z w:_→ℂ) h,(∀i j,0≤p i j)→(∑i,∑j,p i j)=1→(∀i,μ i=∑j,p i j)→(∀j,ν j=∑i,p i j)→(∀i,‖V i‖≤D∧‖A i‖≤D)→(∀j,0≤b j∧b j≤a j∧a j+t≤L∧c j∈Set.Icc 0 1∧‖r j‖=1)→(∀j k,c j≠c k→e^t≤|c j-c k|)→(∀i j,0<p i j→Ψ (r j) (z j) (e^b j) (e^a j) (V i)∧Ψ (r j) (w j) (e^(b j+t)) (e^(a j+t)) (A i+c j•V i))→(∀k (q:F n→F k→ℝ) (b a:_→ℝ) (r z w:_→ℂ),(∀i j,0≤q i j)→(∀i,∑j,q i j=μ i)→(∀j,0≤b j∧b j≤a j∧a j≤L∧‖r j‖=1)→(∀i j,0<q i j→Ψ (r j) (z j) (e^b j) (e^a j) (V i)∧Ψ (r j) (w j) (e^b j) (e^a j) (A i))→(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j-ℒ (q i j/(μ i*∑l,q l j))/ℒ (1/e)))≤h)→(∑j,ν j*((1+γ)*b j+(1-γ)*a j))-(∑i,∑j,p i j*(ℒ (p i j/(μ i*ν j))+2*ℒ ((∑k,if c k=c j then p i k else 0)/μ i)))/ℒ (1/e)≤h+γ*t+κ)

theorem rawPositiveTransport_iff : RawPositiveTransport ↔ PositiveTransport := by
  simp only [RawPositiveTransport, PositiveTransport,
    Submission.Lib.BR3PacketCredit.PositiveTransport, and_assoc]

end Submission.Obl.br3_forced_root_gap_rate_improvement

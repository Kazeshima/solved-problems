import ConvexLarge.FlatNet
import ConvexLarge.ReadTour

/-! Complete the variable queues by fixed last exits. The resulting
tour is recoverable from the labels seen at its successive states. -/
namespace ConvexLarge.Flat
open List

variable {K C L D : ℕ} {A : Layer K C D} {f g : Assignment L D K C}
  {v u : Place L D} {hD : 0 < D} {R : Queues (Place L D)}

theorem all_moves (h : Pairing (send L hD) (slide L hD) R) (hK : 0 < K) (hC : 0 < C)
    (hu : u ∈ concatQ (network A f hD) R v) : Moves hD K v u := by
  rcases mem_append.mp hu with hm|hm
  · exact network_moves hC hm
  exact guide_moves h hK hm

theorem schedule_legal (h : Pairing (send L hD) (slide L hD) R) (hK : 0 < K) (hC : 0 < C)
    (A : Layer K C D) (f : Assignment L D K C) :
    Legal height prior (K+1) (concatQ (network A f hD) R) :=
  fun _ _ he => (all_moves h hK hC he).legal

theorem schedule_compatible (h : Pairing (send L hD) (slide L hD) R) (hK : 0 < K) (hC : 0 < C)
    (A : Layer K C D) (f g : Assignment L D K C) :
    Compatible height (concatQ (network A f hD) R) (concatQ (network A g hD) R) := by
  intro v
  by_cases hv : Interior D v.1
  · right
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := all_moves h hK hC ha
    obtain ⟨j,_,rfl⟩ := all_moves h hK hC hb
    rw [send_height,send_height] at he
    have hu (z : Slot D) := middle_neighbors (y:=v.1) hD hv.1 hv.2 z
    have hi : i=j := by
      apply Fin.ext
      exact Nat.add_left_cancel ((hu i).symm.trans ((congrArg (· + D) he).trans (hu j)))
    rw [hi]
  left
  simp [concatQ,network,order,hv]

theorem schedule_tours (hL : 0 < L) (hD : 0 < D) (hK : 0 < K) (hC : 0 < C)
    (A : Layer K C D) :
    ∃ (R : Queues (Place L D)) (run : Assignment L D K C → List (Place L D)),
      Pairing (send L hD) (slide L hD) R ∧
      (∀ f, Tour (concatQ (network A f hD) R) (root hL D) (run f)) ∧
      Function.Injective (fun f => (run f).map height) := by
  obtain ⟨R,d,hp,hd⟩ := (routes hL hD).guide
  have he (f : Assignment L D K C) :=
    euler ((network_balanced A f hD hC).append hp.balanced) (hd.append _)
  let run (f : Assignment L D K C) := Classical.choose (he f)
  have ht (f) : Tour (concatQ (network A f hD) R) (root hL D) (run f) :=
    Classical.choose_spec (he f)
  refine ⟨R,run,hp,ht,?_⟩
  intro f g hh
  have hi := (ht f).rebuild (ht g) (schedule_compatible hp hK hC A f g) hh
  apply network_inj (a:=A) (hD:=hD) hC
  funext v
  exact append_cancel_right (congrFun hi v)

end ConvexLarge.Flat

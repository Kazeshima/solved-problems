import Separation.Rigidity

/-!
# An exact exchange from a minimum mask

If the displayed mask does not already admit an exact exchange,
the classification permits the relabeling of Ma, Zhang and Hughes.
The companion proof then gives the full shifted degree vector.
-/

namespace Hughes.Separation
variable {α : Type} {L a P b Q c R : List α}

theorem repair (hw : minimum L a P b Q c R) (hPQ : P++Q=Q++P)
    (hbad : FourDegrees L a P b Q c R 1 1 1 1) :
    ∃ d : List α, 0<d.length ∧ P=d++b ∧ P++Q=d++(b++Q) ∧
      a++P++b++Q++c=a++d++b++(b++Q)++c ∧
      minimum L a d b (b++Q) c R ∧ FourDegrees L a d b (b++Q) c R 2 1 1 2 := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hf⟩ := hw.classify hPQ hbad
  exact hf.repair L R hw

theorem commuting_descent (hw : minimum L a P b Q c R) (hPQ : P++Q=Q++P) :
    ∃ P' Q' : List α, 0<P'.length ∧ 0<Q'.length ∧
      P'++Q'=P++Q ∧ a++P'++b++Q'++c=a++P++b++Q++c ∧
      minimum L a P' b Q' c R ∧ descent L a P' b Q' c R := by
  rcases exchange_cases L a P b Q c R with hd|hbad
  · obtain ⟨_,_,_,hp,hq⟩ := hw.positive
    exact ⟨P,Q,hp,hq,rfl,rfl,hw,hd⟩
  obtain ⟨d,hp,_,hv,hout,hw',hf⟩ := repair hw hPQ hbad
  exact ⟨d,b++Q,hp,hw'.positive.2.2.2.2,hv.symm,hout.symm,hw',Or.inl hf.first_left⟩

end Hughes.Separation

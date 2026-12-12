import PauliPeriod.Pauli

/-! Quadratic shears after swapping the two data registers are third-level.
The same criterion applies with one untouched selector wire. -/

namespace PauliPeriod

variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]

theorem Aff.fst {p : V → W × U} (h : Aff p) : Aff (fun x => (p x).1) :=
  (aff_additive (p := Prod.fst) (fun _ _ => rfl)).comp h

theorem Aff.snd {p : V → W × U} (h : Aff p) : Aff (fun x => (p x).2) :=
  (aff_additive (p := Prod.snd) (fun _ _ => rfl)).comp h

variable [Module Bit V]

theorem parity_sub (x y : V) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (twice y)]

theorem pair_three {F : V → V} (h : Quad F) : Stage (pauli _) 2 (Mon.pure (pair F)) := by
  have I : Aff (fun x : V × V => x) := aff_id
  apply three
  · exact (I.snd.toQuad.add (I.fst.pre h)).pair I.fst.toQuad
  · rintro ⟨v,w⟩
    have e : (fun x => pair F ((pair F)⁻¹ x + (v,w))) =
        (fun x : V × V => (x.1+w, x.2+v+inc F w x.1)) := by
      funext x
      change (x.1+w, x.2+F x.1+v+F (x.1+w)) = _
      rw [inc,parity_sub]
      congr 1
      abel
    rw [e]
    exact (I.fst.add (aff_const w)).pair ((I.snd.add (aff_const v)).add ((h w).comp I.fst))

theorem pair_aff {F : V → V} (h : Stage (pauli _) 1 (Mon.pure (pair F))) : Aff F := by
  have e := (aff_of_clifford h).snd.comp ((aff_const (0 : V)).pair (aff_id (V := V)))
  simpa only [Mon.pure_p, pair_apply, zero_add] using e

def combo (G : Bit → V → V) (x : Bit × V) := G x.1 x.2

theorem select_three {G : Bit → V → V} (h : Quad (combo G)) :
    Stage (pauli _) 2 (Mon.pure (selectGate G)) := by
  have I : Aff (fun x : Bit × V × V => x) := aff_id
  have J := I.fst.pair I.snd.fst
  apply three
  · exact I.fst.toQuad.pair ((I.snd.snd.toQuad.add (J.pre h)).pair I.snd.fst.toQuad)
  · rintro ⟨u,v,w⟩
    have e : (fun x => selectGate G ((selectGate G)⁻¹ x + (u,v,w))) =
        (fun x : Bit × V × V =>
          (x.1+u,x.2.1+w,x.2.2+v+inc (combo G) (u,w) (x.1,x.2.1))) := by
      funext x
      change (x.1+u,x.2.1+w,x.2.2+G x.1 x.2.1+v+G (x.1+u) (x.2.1+w)) = _
      rw [inc,parity_sub]
      simp only [combo, Prod.mk_add_mk, Prod.mk.injEq, true_and]
      abel
    rw [e]
    exact (I.fst.add (aff_const u)).pair ((I.snd.fst.add (aff_const w)).pair
      ((I.snd.snd.add (aff_const v)).add ((h (u,w)).comp J)))

theorem select_aff {G : Bit → V → V}
    (h : Stage (pauli _) 1 (Mon.pure (selectGate G))) : Aff (combo G) := by
  have I : Aff (fun x : Bit × V => x) := aff_id
  have e := (aff_of_clifford h).snd.snd.comp (I.fst.pair ((aff_const 0).pair I.snd))
  simpa only [Mon.pure_p, select_apply, pair_apply, zero_add, combo] using e

theorem select_delta {G : Bit → V → V}
    (h : Stage (pauli _) 1 (Mon.pure (selectGate G))) (a b : V) :
    G 1 a + G 0 a = G 1 b + G 0 b := by
  have t := select_aff h (1,0) (0,a) (0,b)
  simpa only [inc, parity_sub, combo, Prod.mk_add_mk, zero_add, add_zero] using t

end PauliPeriod

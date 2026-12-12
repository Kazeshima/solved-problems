import Shared.Basics

/-!
Local separation of letters. Common nonconstant factors may occur
arbitrarily many times, provided each occurrence is free of repeats
inside and has no immediate neighbour from the factor itself.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def Mixed (w : List α) := ∃ x ∈ w, ∃ y ∈ w, x ≠ y

def Avoid (z r : List α) := ∀ x ∈ z, ∀ t, r ≠ x::t

def Protected (u v : List α) :=
  ∀ ⦃p q z r s⦄, u = p++z++r → v = q++z++s → Mixed z →
    z.Nodup ∧ Avoid z r ∧ Avoid z s ∧ Avoid z p.reverse ∧ Avoid z q.reverse

theorem Mixed.rev (h : Mixed w) : Mixed w.reverse := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  exact ⟨x,by simpa,y,by simpa,he⟩

theorem Mixed.two (h : x ≠ y) (s : List α) : Mixed (x::y::s) :=
  ⟨x,by simp,y,by simp,h⟩

theorem Mixed.of_long (h : w.Nodup) (hn : 1 < w.length) : Mixed w := by
  cases w with
  | nil => simp at hn
  | cons x w =>
    cases w with
    | nil => simp at hn
    | cons y w =>
      exact .two (fun he => (List.nodup_cons.mp h).1 (by simp [he])) _

theorem Avoid.pre (h : Avoid w (u++v)) : Avoid w u := by
  intro x hx t he
  exact h x hx (t++v) (by simp [he])

theorem Avoid.drop (h : Avoid (u++v) w) : Avoid v w := by
  intro x hx
  exact h x (List.mem_append_right _ hx)

theorem Protected.symm (h : Protected u v) : Protected v u := by
  intro _ _ _ _ _ hv hu hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h hu hv hm
  exact ⟨h₁,h₃,h₂,h₅,h₄⟩

theorem Protected.reverse (h : Protected u v) : Protected u.reverse v.reverse := by
  intro p q z r s hu hv hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    (p:=r.reverse) (q:=s.reverse) (r:=p.reverse) (s:=q.reverse)
    (by simpa using congrArg List.reverse hu)
    (by simpa using congrArg List.reverse hv) hm.rev
  exact ⟨by simpa [List.Nodup,List.pairwise_reverse,ne_comm] using h₁,
    by simpa [Avoid] using h₄, by simpa [Avoid] using h₅,
    by simpa [Avoid] using h₂, by simpa [Avoid] using h₃⟩

theorem Protected.pre {a b : List α} (h : Protected (u++a) (v++b)) : Protected u v := by
  intro p q z r s hu hv hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h (p:=p) (q:=q) (r:=r++a) (s:=s++b)
    (by simp [hu]) (by simp [hv]) hm
  exact ⟨h₁,h₂.pre,h₃.pre,h₄,h₅⟩

theorem Protected.post {a b : List α} (h : Protected (a++u) (b++v)) : Protected u v := by
  have hh : Protected (u.reverse++a.reverse) (v.reverse++b.reverse) := by simpa using h.reverse
  simpa using hh.pre.reverse

def Aligned (u v : List α) :=
  ∀ ⦃w a b⦄, u = w++a → v = w++b → Avoid w a ∧ Avoid w b

theorem Aligned.tail (h : Aligned (x::u) (x::v)) : Aligned u v := by
  intro w a b hu hv
  obtain ⟨h₁,h₂⟩ := h (w:=x::w) (a:=a) (b:=b) (by simp [hu]) (by simp [hv])
  exact ⟨(show Avoid ([x]++w) a from h₁).drop,(show Avoid ([x]++w) b from h₂).drop⟩

theorem Aligned.symm (h : Aligned u v) : Aligned v u := by
  intro w a b hv hu
  exact (h hu hv).symm

theorem Aligned.nodup (h : Aligned (w++u) (w++v)) : w.Nodup := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have ht : Aligned (x::(w++u)) (x::(w++v)) := h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ht.tail⟩
    intro hx
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
    have := h (w:=x::a) (a:=x::(b++u)) (b:=x::(b++v)) (by simp) (by simp)
    exact this.1 x (by simp) _ rfl

theorem Protected.aligned (h : Protected (x::y::u) (x::y::v)) (he : x ≠ y) :
    Aligned (x::y::u) (x::y::v) := by
  intro w a b hu hv
  cases w with
  | nil => simp [Avoid]
  | cons z w =>
    obtain ⟨rfl,hu'⟩ := List.cons.inj hu
    have hv' := (List.cons.inj hv).2
    cases w with
    | nil =>
      change y::u = a at hu'
      change y::v = b at hv'
      subst a b
      simp [Avoid,Ne.symm he]
    | cons t w =>
      obtain ⟨rfl,_⟩ := List.cons.inj hu'
      have := h (p:=[]) (q:=[]) hu hv (.two he _)
      exact ⟨this.2.1,this.2.2.1⟩

def Neat (m : Mask α) := Protected (ins m) (base m)

theorem Neat.rev (h : Neat m) : Neat m.reverse := by
  simpa [Neat, ins, base] using Protected.reverse h

theorem Neat.pre (h : Neat (m++n)) : Neat m := by
  simp only [Neat,ins,base,read_append] at h
  exact h.pre

theorem Neat.post (h : Neat (m++n)) : Neat n := by
  simp only [Neat,ins,base,read_append] at h
  exact h.post

theorem Neat.cons {a : Bool × α} (h : Neat (a::m)) : Neat m :=
  (show Neat ([a]++m) from h).post

end Hughes.Gap.Shared

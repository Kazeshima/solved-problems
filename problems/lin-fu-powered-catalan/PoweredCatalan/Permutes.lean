import PoweredCatalan.Records

/-! The two-way permutation decomposition and the common gluing rule. -/

noncomputable section
namespace PoweredCatalan
open Finset
open scoped Classical

def permView (M : ℕ) (u : Word) : View :=
  ⟨rmin u,lmin u,rmax u,asc u,u.headD 0,riseTop M u,
   (records u).filter (· < riseTop M u)⟩

def avoiders (a : Word) := a.permutations.toFinset.filter Avoid

abbrev blocks (M : ℕ) (a : Word) := pieces a avoiders avoiders (riseTop M)

def paste (x : ℕ) (i : Joint Word) : Word := i.2.1 ++ x :: i.2.2

variable {M x : ℕ} {a p r l v : Word}

theorem mem_avoiders : l ∈ avoiders a ↔ l.Perm a ∧ Avoid l := by
  simp [avoiders,List.mem_permutations]

theorem Separate.glue_perm (h : Separate x M l v) (hv : v.Perm r)
    (ht : high r < riseTop M l) :
    permView M (l ++ x::v) =
      glue x r (permView M l) (bridge r (permView M v)) := by
  have he : r = [] ↔ v = [] := by
    constructor
    · intro e; exact (e ▸ hv : v.Perm []).eq_nil
    · intro e; exact (e ▸ hv.symm : r.Perm []).eq_nil
  have hu : high v < riseTop M l := by rw [high_perm hv]; exact ht
  have hb := high_perm hv
  have hn : nonempty r = nonempty v := by simp only [nonempty,he]
  simp only [permView,glue,bridge,h.rcount,h.lcount,h.rmax_glue hu,
    h.ascent_count,h.first,h.rec_low hu]
  simp only [h.top hu,he,hn,hb]
  by_cases hg : v = [] <;> simp only [hg,if_true,if_false]

theorem blocks_ok (ha : Alphabet M (x :: a))
    (hi : (⟨(p,r),(l,v)⟩ : Joint Word) ∈ blocks M a) :
    Shard p r a ∧ l.Perm p ∧ v.Perm r ∧ Separate x M l v ∧
    high r < riseTop M l ∧ (l ++ x::v) ∈ avoiders (x::a) := by
  obtain ⟨h,hl,hv,ht⟩ := mem_pieces.mp hi
  obtain ⟨pl,al⟩ := mem_avoiders.mp hl
  obtain ⟨pv,av⟩ := mem_avoiders.mp hv
  have hp := (pl.append pv).trans h.perm
  have hs := Separate.of_perm ha hp
  exact ⟨h,pl,pv,hs,ht,mem_avoiders.mpr ⟨List.perm_middle.trans (hp.cons _),
    hs.split.mpr ⟨al,av,by rw [high_perm pv]; exact ht⟩⟩⟩

theorem paste_ok (ha : Alphabet M (x::a)) (i : Joint Word) (hi : i ∈ blocks M a) :
    paste x i ∈ avoiders (x::a) := by
  rcases i with ⟨⟨p,r⟩,l,v⟩
  exact (blocks_ok ha hi).2.2.2.2.2

theorem cut_at_min {s t : Word} (hl : ∀ i ∈ l, x < i ∧ i < M)
    (hs : ∀ i ∈ s, x < i ∧ i < M)
    (he : l ++ x::v = s ++ x::t) : l = s ∧ v = t := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact ⟨rfl,(List.cons.inj he).2⟩
    | cons y s =>
      have hh := (hs y (.head _)).1
      have hg := (List.cons.inj he).1
      omega
  | cons u l ih =>
    cases s with
    | nil =>
      have hh := (hl u (.head _)).1
      have hg := (List.cons.inj he).1
      omega
    | cons y s =>
      obtain ⟨rfl,h⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := ih (fun i hi => hl _ (.tail _ hi)) (fun i hi => hs _ (.tail _ hi)) h
      trivial

theorem paste_inj (ha : Alphabet M (x::a)) : Set.InjOn (paste x) ↑(blocks M a) := by
  rintro ⟨⟨p,r⟩,l,v⟩ hi ⟨⟨q,b⟩,s,t⟩ hj he
  obtain ⟨h,hl,hv,f,_⟩ := blocks_ok ha hi
  obtain ⟨g,hs,ht,d,_⟩ := blocks_ok ha hj
  obtain ⟨rfl,rfl⟩ := cut_at_min f.left d.left he
  obtain ⟨rfl,rfl⟩ := h.unique g (hl.symm.trans hs) (hv.symm.trans ht) ha.cons.2.2.nodup
  rfl

theorem paste_surj (ha : Alphabet M (x :: a)) :
    Set.SurjOn (paste x) ↑(blocks M a) ↑(avoiders (x::a)) := by
  intro w hw
  obtain ⟨hp,hv⟩ := mem_avoiders.mp hw
  obtain ⟨l,v,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr (.head _))
  have hh := (List.perm_middle.symm.trans hp).cons_inv
  obtain ⟨p,r,h,hl,hr⟩ := Shard.exists_sort hh
  obtain ⟨al,av,ht⟩ := (Separate.of_perm ha hh).split.mp hv
  rw [high_perm hr] at ht
  exact ⟨⟨(p,r),l,v⟩,mem_pieces.mpr ⟨h,
    mem_avoiders.mpr ⟨hl,al⟩,mem_avoiders.mpr ⟨hr,av⟩,ht⟩,rfl⟩

theorem permutation_split (ha : Alphabet M (x :: a)) (f : View → ℤ) :
    ∑ w ∈ avoiders (x::a), f (permView M w) =
    ∑ i ∈ splits a, ∑ l ∈ avoiders i.1, ∑ v ∈ avoiders i.2,
      if high i.2 < riseTop M l then f (glue x i.2 (permView M l) (bridge i.2 (permView M v)))
      else 0 := by
  symm
  rw [← sum_pieces a avoiders avoiders (riseTop M)
    (fun r l v => f (glue x r (permView M l) (bridge r (permView M v))))]
  apply sum_nbij (paste x) (paste_ok ha) (paste_inj ha) (paste_surj ha)
  rintro ⟨⟨p,r⟩,l,v⟩ hi
  obtain ⟨_,_,hv,h,ht,_⟩ := blocks_ok ha hi
  exact congrArg f (h.glue_perm hv ht).symm

end PoweredCatalan

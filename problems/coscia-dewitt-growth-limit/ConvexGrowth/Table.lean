import ConvexGrowth.Certificate

/-! A small certificate that the unrestricted lower rate exceeds two,
using only kernel reductions on a table of states. -/
namespace ConvexGrowth.Window

structure Link where
  d : ℕ
  r : ℕ
  target : ℕ

def Link.command (e : Link) := (e.d, e.r)

structure Node where
  x : ℤ
  y : ℤ
  used : List ℕ
  deriving DecidableEq

def origin : Node := ⟨-2,-1,[]⟩

def Node.state (s : Node) : State := ⟨s.x,s.y,s.used.toFinset⟩

def Node.shift (s : Node) (e : Link) : Node :=
  ⟨s.y-e.r, (e.d:ℤ)-e.r, ((e.d::s.used).filter (fun x => e.r < x)).map (fun x => x-e.r)⟩

def agree (s t : Node) : Bool :=
  decide (s.x=t.x ∧ s.y=t.y ∧ s.used ⊆ t.used ∧ t.used ⊆ s.used)

structure Row where
  node : Node
  weight : ℕ
  level : ℕ
  edges : List Link

abbrev Table := List Row

def entry (p : Table) (i : ℕ) : Row := p.getD i ⟨origin,0,0,[]⟩

def goodEdge (k W : ℕ) (p : Table) (s : Node) (e : Link) : Bool :=
  decide (e.target < p.length ∧ e.r ≤ W+1 ∧ e.d ≤ W ∧ e.d ∉ s.used ∧
    s.x+e.d ≤ 2*s.y+k ∧ e.r ∉ e.d::s.used) &&
  agree (s.shift e) (entry p e.target).node &&
  (List.range e.r).all (fun i => decide (i ∈ e.d::s.used))

def goodRow (k W a b B D : ℕ) (p : Table) (r : Row) : Bool :=
  decide (r.weight ≤ B ∧ r.level ≤ D ∧ (r.edges.map Link.command).Nodup ∧
    a*r.weight ≤ b * (r.edges.map (fun e => (entry p e.target).weight)).sum) &&
  (decide (r.node = origin) || r.edges.any fun e => (entry p e.target).level < r.level) &&
  r.edges.all (goodEdge k W p r.node)

def goodTable (k W a b B D : ℕ) (p : Table) : Bool :=
  decide ((entry p 0).node = origin ∧ 0 < (entry p 0).weight ∧ 0 < p.length) &&
  p.all (goodRow k W a b B D p)

noncomputable def full (k W : ℕ) (s : State) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (W+1) ×ˢ Finset.range (W+2)).filter
    (fun c => Legal k W s c.1 c.2)

variable {k W a b B D : ℕ} {p : Table} {r : Row} {e : Link} {s t : Node}

theorem mem_full {u : State} {c : ℕ × ℕ} :
    c ∈ full k W u ↔ Legal k W u c.1 c.2 ∧ c.2 ≤ W+1 := by
  simp only [full,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨_,hr⟩,h⟩
    exact ⟨h,by omega⟩
  rintro ⟨h,hr⟩
  have := h.1
  exact ⟨⟨by omega,by omega⟩,h⟩

theorem full_subgraph (k W : ℕ) : Subgraph k W (full k W) :=
  fun _ _ h => (mem_full.mp h).1

theorem agree_states (h : agree s t) : s.state=t.state := by
  simp only [agree,decide_eq_true_eq] at h
  have he : s.used.toFinset = t.used.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact ⟨fun hx => h.2.2.1 hx,fun hx => h.2.2.2 hx⟩
  simp only [Node.state,h.1,h.2.1,he]

theorem shift_state (s : Node) (e : Link) :
    (s.shift e).state = advance s.state e.d e.r := by
  simp only [Node.shift,Node.state,advance]
  congr 1
  ext i
  simp [List.mem_map,Finset.mem_image]

theorem entry_mem {i : ℕ} (h : i < p.length) : entry p i ∈ p := by
  simp [entry,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

theorem goodEdge_spec (h : goodEdge k W p s e) :
    entry p e.target ∈ p ∧ e.command ∈ full k W s.state ∧
    advance s.state e.d e.r = (entry p e.target).node.state := by
  simp only [goodEdge,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨ht,hr,hd,hu,hv,hm⟩,he⟩,hg⟩ := h
  refine ⟨entry_mem ht,mem_full.mpr ⟨⟨hd,?_,hv,?_,?_⟩,hr⟩,
    (shift_state s e).symm.trans (agree_states he)⟩
  · simpa [Node.state,Link.command] using hu
  · simpa [Node.state,Link.command] using hm
  intro i hi
  simpa [Node.state,Link.command] using hg i hi

theorem goodRow_spec (h : goodRow k W a b B D p r) :
    r.weight ≤ B ∧ r.level ≤ D ∧ (r.edges.map Link.command).Nodup ∧
    a*r.weight ≤ b * (r.edges.map (fun e => (entry p e.target).weight)).sum ∧
    (r.node=origin ∨ ∃ e ∈ r.edges, (entry p e.target).level < r.level) ∧
    ∀ e ∈ r.edges, goodEdge k W p r.node e := by
  simp only [goodRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true,List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,h.1.2,h.2⟩

theorem compare_edges {L : List Link} (f : Link → ℕ) {S : Finset (ℕ × ℕ)}
    (g : ℕ × ℕ → ℕ) (hu : (L.map Link.command).Nodup)
    (ht : ∀ e ∈ L, e.command ∈ S ∧ f e ≤ g e.command) :
    (L.map f).sum ≤ ∑ c ∈ S, g c := by
  induction L generalizing S with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons,List.nodup_cons] at hu
    obtain ⟨he,h⟩ := ht e (by simp)
    rw [List.map_cons,List.sum_cons,← Finset.add_sum_erase _ g he]
    refine Nat.add_le_add h (ih hu.2 ?_)
    intro c hc
    obtain ⟨hc',hv⟩ := ht c (by simp [hc])
    have hn : c.command ≠ e.command := fun h =>
      hu.1 (List.mem_map.mpr ⟨c,hc,h⟩)
    exact ⟨Finset.mem_erase.mpr ⟨hn,hc'⟩,hv⟩

theorem origin_path (k W n : ℕ) :
    1 ≤ (ways (full k W) n origin.state).card := by
  induction n with
  | zero => simp [ways,origin,Node.state,root]
  | succ n ih =>
    have he : (0,1) ∈ full k W origin.state :=
      mem_full.mpr ⟨(loop_one k W).1.1,by omega⟩
    rw [ways_succ,mulAdj]
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
    have hh : advance origin.state 0 1 = origin.state := (loop_one k W).2
    simpa only [hh] using ih

def Valid (k W a b B D : ℕ) (p : Table) :=
  ∀ r ∈ p, goodRow k W a b B D p r

theorem table_path (hv : Valid k W a b B D p) (hr : r ∈ p) {n : ℕ}
    (hn : r.level ≤ n) : 1 ≤ (ways (full k W) n r.node.state).card := by
  induction n generalizing r with
  | zero =>
    obtain ⟨_,_,_,_,h,_⟩ := goodRow_spec (hv r hr)
    rcases h with h | ⟨e,he,h⟩
    · rw [h]; exact origin_path _ _ _
    omega
  | succ n ih =>
    obtain ⟨_,_,_,_,h,ht⟩ := goodRow_spec (hv r hr)
    rcases h with h | ⟨e,he,h⟩
    · rw [h]; exact origin_path _ _ _
    obtain ⟨hm,hc,hq⟩ := goodEdge_spec (ht e he)
    rw [ways_succ,mulAdj]
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc)
    simp only [Link.command,hq]
    exact ih hm (by omega)

theorem table_powers (hv : Valid k W a b B D p) (hr : r ∈ p) (n : ℕ) :
    a^n*r.weight ≤ (b^n*B)*(ways (full k W) (D+n) r.node.state).card := by
  induction n generalizing r with
  | zero =>
    obtain ⟨hw,hl,_⟩ := goodRow_spec (hv r hr)
    simpa using Nat.mul_le_mul hw (table_path hv hr hl)
  | succ n ih =>
    obtain ⟨_,_,hu,hw,_,ht⟩ := goodRow_spec (hv r hr)
    rw [pow_succ,Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ hw)
    rw [← Nat.mul_assoc,Nat.mul_comm (a^n) b,Nat.mul_assoc,Nat.add_succ D n,
      ways_succ,pow_succ',Nat.mul_assoc b (b^n) B,Nat.mul_assoc b (b^n*B)]
    apply Nat.mul_le_mul_left
    unfold mulAdj
    rw [← List.sum_map_mul_left, Finset.mul_sum]
    apply compare_edges _ _ hu
    intro e he
    obtain ⟨hm,hc,hq⟩ := goodEdge_spec (ht e he)
    refine ⟨hc,?_⟩
    simp only [Link.command,hq]
    exact ih hm

theorem table_count (h : goodTable k W a b B D p) (n : ℕ) :
    a^n ≤ (b^n*B)*returnCount k W (D+n) := by
  simp only [goodTable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨he,hp,hn⟩,hv⟩ := h
  have hh := table_powers (show Valid k W a b B D p from hv) (entry_mem hn) n
  rw [he] at hh
  have hh' : a^n ≤ a^n * (entry p 0).weight := by
    simpa using Nat.mul_le_mul_left (a^n) (show 1 ≤ (entry p 0).weight from hp)
  exact (hh'.trans hh).trans (Nat.mul_le_mul_left _ (ways_le (full_subgraph k W) _))

theorem frames_increase {j : ℕ} (hj : j ≤ k) (n : ℕ) :
    frameCount j n ≤ frameCount k n := by
  apply Finset.card_le_card
  intro l hl
  obtain ⟨⟨hp,hu⟩,hh⟩ := mem_framed.mp hl
  refine mem_framed.mpr ⟨⟨hp,?_⟩,hh⟩
  intro p x y z q he
  exact (hu p x y z q he).trans (Nat.add_le_add_left hj _)

theorem table_growth {j : ℕ} (h : goodTable j W a b B D p)
    (hj : j ≤ k) (hk : k ≥ 3) (hb : 0 < b) (hd : 0 < D) :
    (a:ℝ) / b ≤ rate k := by
  have h₀ : 0 < rate k := lt_trans zero_lt_one (one_lt_rate hk)
  have h₁ : 0 < (b:ℝ) := by exact_mod_cast hb
  by_contra! hq
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((B:ℝ)*rate k ^ D) ((one_lt_div h₀).mpr hq)
  have hh := (table_count h n).trans (Nat.mul_le_mul_left _ ((return_le j W (D+n)).trans
    (frames_increase hj _)))
  have ht := (to_repeat (overlap_copies k (by omega : 0 < D+n))).bound hk
  rw [div_pow,lt_div_iff₀ (by positivity),div_pow,lt_div_iff₀ (by positivity)] at hn
  rw [mul_assoc (B:ℝ),← pow_add,mul_comm _ ((b:ℝ)^n),← mul_assoc] at hn
  have hh' : (a:ℝ)^n ≤ ((b:ℝ)^n*B) * (frameCount k (D+n+2):ℝ) := by exact_mod_cast hh
  exact not_lt.mpr (hh'.trans (mul_le_mul_of_nonneg_left ht (by positivity))) hn

end ConvexGrowth.Window

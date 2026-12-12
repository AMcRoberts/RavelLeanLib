import Foundations.Substitutions.WilsonTick.FieldContinuumRefinementCharge
import Foundations.Substitutions.WilsonTick.FieldContinuumStapleClosingReturns

/-! The forest on the native rail retains its exact old reads.
New rows attach through shortest paths to the rail, with each link
read at its own original time. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Each tag keeps its recorded address and a path back to that
address from the terminal row. -/
def datedReadsWithin (tube : Finset (PinnedLink N a n)) (x : Row a n)
    (Q : List (ℕ × Step)) (radius : ℕ) : Prop :=
  ∀ q ∈ Q, ∃ e ∈ tube, e.1.val = q.1 ∧ e.2.2.val = q.2.dir ∧
    ∃ p : (heldShellAddressGraph tube).Walk x e.2.1, p.length ≤ radius

set_option maxHeartbeats 2000000 in
/-- Extend a forest on marked rail rows by shortest attachments
through the recorded tube. Old parent occurrences and their paths
remain literal prefixes. Each new tail uses at most the spatial
length of an available route to the old rail. -/
theorem HeldShellForest.extend_along_rail
    {R : Finset (PinnedLink N a n)} (seed : HeldShellForest R)
    (rail : Finset (Row a n)) (tube : Finset (PinnedLink N a n)) (held : tube ⊆ R)
    (seedParents : ∀ x, seed.depth x ≠ 0 → x ∈ rail ∧ seed.parent x ∈ rail) :
    ∃ F : HeldShellForest R,
      seed.frameSupport ⊆ F.frameSupport ∧
      F.frameSupport ⊆ seed.frameSupport ∪ tube ∧
      (∀ x ∈ rail, F.nativePath x = seed.nativePath x ∧
        F.datedSpatialPath x = seed.datedSpatialPath x ∧ F.rootVertex x = seed.rootVertex x) ∧
      ∀ x m, (∃ y ∈ rail, ∃ p : (heldShellAddressGraph tube).Walk x y, p.length ≤ m) →
        ∃ y ∈ rail, ∃ (P : Walk) (Q : List (ℕ × Step)), F.nativePath x = seed.nativePath y ++ P ∧
          F.datedSpatialPath x = seed.datedSpatialPath y ++ Q ∧ Q.length ≤ m ∧
          F.rootVertex x = seed.rootVertex y ∧
          (∃ p : (heldShellAddressGraph tube).Walk x y, p.length = Q.length) ∧
          datedReadsWithin tube x Q Q.length := by
  classical
  let G := heldShellAddressGraph tube
  let route (x : Row a n) (k : ℕ) :=
    ∃ y ∈ rail, ∃ p : G.Walk x y, p.length = k
  let reach (x : Row a n) := ∃ k, route x k
  let dist (x : Row a n) : ℕ := if h : reach x then Nat.find h else 0
  let roof : ℕ := Finset.univ.sup seed.depth+1
  have roof_gt (x) : seed.depth x < roof :=
    Nat.lt_succ_of_le (Finset.le_sup (f := seed.depth) (Finset.mem_univ x))
  have route0 (x) (on : x ∈ rail) : route x 0 := ⟨x,on,.nil,rfl⟩
  have dist_le (x k) (p : route x k) : dist x ≤ k := by
    rw [show dist x = Nat.find (show reach x from ⟨k,p⟩) from dif_pos _]
    exact Nat.find_min' _ p
  have shortest (x) (h : reach x) : route x (dist x) := by
    simpa only [dist,dif_pos h] using Nat.find_spec h
  have zero_mem (x) (h : reach x) (hz : dist x = 0) : x ∈ rail := by
    obtain ⟨y,hy,p,len⟩ := shortest x h
    have l : p.length = 0 := len.trans hz
    have eq := p.eq_of_length_eq_zero l
    exact eq ▸ hy
  let Child := Row a n × WilsonFreeHistoryLink N a n × Bool
  let good (x : Row a n) (p : Child) :=
    reach p.1 ∧ dist p.1 < dist x ∧ (p.2.1.1.succ,p.2.1.2) ∈ tube ∧
      (if p.2.2 then p.1 = p.2.1.2.1 ∧ x = forward a p.2.1.2.1 p.2.1.2.2
       else p.1 = forward a p.2.1.2.1 p.2.1.2.2 ∧ x = p.2.1.2.1)
  have step (x) (outside : x ∉ rail) (h : reach x) : ∃ p, good x p := by
    obtain ⟨y,hy,p,len⟩ := shortest x h
    have pn : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr
      (len.symm ▸ Nat.pos_of_ne_zero (fun eq => outside (zero_mem x h eq)))
    have tail : route p.snd p.tail.length := ⟨y,hy,p.tail,rfl⟩
    have lt : dist p.snd < dist x := by
      have m := dist_le p.snd _ tail
      have o := p.length_tail_add_one pn
      omega
    obtain ⟨_,l,hl,b|b⟩ := p.adj_snd pn
    · exact ⟨(p.snd,l,false),⟨_,tail⟩,lt,hl,b.2,b.1⟩
    · exact ⟨(p.snd,l,true),⟨_,tail⟩,lt,hl,b.1,b.2⟩
  let attach (x : Row a n) (h : x ∉ rail ∧ reach x) : Child :=
    (step x h.1 h.2).choose
  let next (x : Row a n) : Child :=
    if h : x ∉ rail ∧ reach x then attach x h
    else (seed.parent x,seed.link x,seed.forwardRead x)
  let rank (x : Row a n) :=
    if x ∈ rail then seed.depth x else if reach x then roof+dist x else 0
  have rank_on (x) (h : x ∈ rail) : rank x = seed.depth x := if_pos h
  have rank_off (x) (h : x ∉ rail) (r : reach x) : rank x = roof+dist x := by
    simp only [rank,if_neg h,if_pos r]
  have next_on (x) (h : x ∈ rail) : next x = (seed.parent x,seed.link x,seed.forwardRead x) :=
    dif_neg (fun g => g.1 h)
  have next_good (x) (h : x ∉ rail) (r : reach x) : good x (next x) := by
    simp only [next,dif_pos (show x ∉ rail ∧ reach x from ⟨h,r⟩),attach]
    exact (step x h r).choose_spec
  have reachable (x) (hd : rank x ≠ 0) (h : x ∉ rail) : reach x := by
    by_contra r
    exact hd (by simp only [rank,if_neg h,if_neg r])
  let F : HeldShellForest R :=
    { depth := rank
      parent := fun x => (next x).1
      link := fun x => (next x).2.1
      forwardRead := fun x => (next x).2.2
      held := fun x hd => by
        by_cases on : x ∈ rail
        · rw [next_on x on]
          exact seed.held x (fun h => hd ((rank_on x on).trans h))
        · exact held (next_good x on (reachable x hd on)).2.2.1
      parent_lt := fun x hd => by
        by_cases on : x ∈ rail
        · have h : seed.depth x ≠ 0 := fun h => hd ((rank_on x on).trans h)
          rw [next_on x on,rank_on x on,rank_on _ (seedParents x h).2]
          exact seed.parent_lt x h
        · have r := reachable x hd on
          have step' := next_good x on r
          rw [rank_off x on r]
          by_cases inh : (next x).1 ∈ rail
          · rw [rank_on _ inh]
            exact (roof_gt _).trans_le (Nat.le_add_right _ _)
          · rw [rank_off _ inh step'.1]
            exact Nat.add_lt_add_left step'.2.1 roof
      endpoints := fun x hd => by
        by_cases on : x ∈ rail
        · rw [next_on x on]
          exact seed.endpoints x (fun h => hd ((rank_on x on).trans h))
        · exact (next_good x on (reachable x hd on)).2.2.2 }
  have onDepth (x) (hx : x ∈ rail) : F.depth x = seed.depth x := rank_on x hx
  have onData (x) (hx : x ∈ rail) :
      F.parent x = seed.parent x ∧ F.link x = seed.link x ∧ F.forwardRead x = seed.forwardRead x := by
    have h := next_on x hx
    exact ⟨congrArg Prod.fst h,congrArg (fun y : Child => y.2.1) h,
      congrArg (fun y : Child => y.2.2) h⟩
  have kept (x) (on : x ∈ rail) : F.nativePath x = seed.nativePath x ∧
      F.datedSpatialPath x = seed.datedSpatialPath x ∧ F.rootVertex x = seed.rootVertex x := by
    induction k : seed.depth x using Nat.strong_induction_on generalizing x with
    | h k ih =>
      have dz := onDepth x on
      by_cases z : seed.depth x = 0
      · have fz := dz.trans z
        refine ⟨?_,?_,?_⟩
        · rw [HeldShellForest.nativePath.eq_1 F x,HeldShellForest.nativePath.eq_1 seed x,dif_pos fz,dif_pos z]
        · rw [HeldShellForest.datedSpatialPath.eq_1 F x,HeldShellForest.datedSpatialPath.eq_1 seed x,dif_pos fz,dif_pos z]
        · rw [HeldShellForest.rootVertex.eq_1 F x,HeldShellForest.rootVertex.eq_1 seed x,dif_pos fz,dif_pos z]
      · have fz : F.depth x ≠ 0 := fun fz => z (dz.symm.trans fz)
        obtain ⟨p,l,d⟩ := onData x on
        obtain ⟨P,Q,h⟩ := ih _ (k ▸ seed.parent_lt x z) _ (seedParents x z).2 rfl
        refine ⟨?_,?_,?_⟩
        · rw [HeldShellForest.nativePath.eq_1 F x,HeldShellForest.nativePath.eq_1 seed x,dif_neg fz,dif_neg z,p,l,d,P]
        · rw [HeldShellForest.datedSpatialPath.eq_1 F x,HeldShellForest.datedSpatialPath.eq_1 seed x,dif_neg fz,dif_neg z,p,l,d,Q]
        · rw [HeldShellForest.rootVertex.eq_1 F x,HeldShellForest.rootVertex.eq_1 seed x,dif_neg fz,dif_neg z,p,h]
  refine ⟨F,?_,?_,kept,?_⟩
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl
    have d := (Finset.mem_filter.mp hv).2
    have on := (seedParents v d).1
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [onDepth v on]⟩,
      by rw [(onData v on).2.1]⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have d := (Finset.mem_filter.mp hx).2
    by_cases on : x ∈ rail
    · apply Finset.mem_union_left
      rw [(onData x on).2.1]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => d ((onDepth x on).trans h)⟩,rfl⟩
    · exact Finset.mem_union_right _ (next_good x on (reachable x d on)).2.2.1
  · have tail (x) (r : reach x) :
        ∃ y ∈ rail, ∃ (P : Walk) (Q : List (ℕ × Step)), F.nativePath x = seed.nativePath y ++ P ∧
          F.datedSpatialPath x = seed.datedSpatialPath y ++ Q ∧ Q.length ≤ dist x ∧
          F.rootVertex x = seed.rootVertex y ∧
          (∃ p : G.Walk x y, p.length = Q.length) ∧ datedReadsWithin tube x Q Q.length := by
      induction k : dist x using Nat.strong_induction_on generalizing x with
      | h j ih =>
        by_cases on : x ∈ rail
        · obtain ⟨p,q,root⟩ := kept x on
          exact ⟨x,on,[],[],by simpa using p,by simpa using q,by simp,root,⟨.nil,rfl⟩,
            fun _ impossible => (List.not_mem_nil impossible).elim⟩
        · have g := next_good x on r
          have fz : F.depth x ≠ 0 := by
            change rank x ≠ 0
            rw [rank_off x on r]
            dsimp [roof]
            omega
          have lt : dist (F.parent x) < j := k ▸ g.2.1
          obtain ⟨y,hy,P,Q,native,spatial,len,root,⟨walk,walkLen⟩,atDate⟩ :=
            ih _ lt (F.parent x) g.1 rfl
          have edge : G.Adj x (F.parent x) := by
            have ends := g.2.2.2
            change (if F.forwardRead x then _ else _) at ends
            refine ⟨fun eq => (ne_of_lt lt) ((congrArg dist eq).symm.trans k),F.link x,g.2.2.1,?_⟩
            cases hf : F.forwardRead x
            · simp only [hf,Bool.false_eq_true,if_false] at ends
              exact Or.inl ⟨ends.2,ends.1⟩
            · simp only [hf,if_true] at ends
              exact Or.inr ends
          have native_step : ∃ P, F.nativePath x = F.nativePath (F.parent x) ++ P := by
            rw [HeldShellForest.nativePath,dif_neg fz]
            exact ⟨_,rfl⟩
          obtain ⟨p,hp⟩ := native_step
          let l := F.link x
          let q : ℕ × Step := (l.1.val+1,
            if F.forwardRead x then posDir l.2.2.val else negDir l.2.2.val)
          refine ⟨y,hy,P++p,Q++[q],by rw [hp,native,List.append_assoc],
            ?_,?_,?_,⟨.cons edge walk,?_⟩,?_⟩
          · rw [HeldShellForest.datedSpatialPath.eq_1 F x,dif_neg fz,spatial,List.append_assoc]
          · simp only [List.length_append,List.length_singleton]
            omega
          · rw [HeldShellForest.rootVertex,dif_neg fz,root]
          · simp [walkLen]
          · intro v hv
            rcases List.mem_append.mp hv with old|new
            · obtain ⟨e,on,date,dir,r,rlen⟩ := atDate v old
              exact ⟨e,on,date,dir,.cons edge r,by simpa using Nat.succ_le_succ rlen⟩
            · obtain rfl := List.mem_singleton.mp new
              refine ⟨(l.1.succ,l.2),g.2.2.1,rfl,?_,?_⟩
              · cases hf : F.forwardRead x <;> simp [q,hf,posDir,negDir]
              · have ends := F.endpoints x fz
                change (if F.forwardRead x then F.parent x = l.2.1 ∧ _
                  else _ ∧ x = l.2.1) at ends
                cases hf : F.forwardRead x
                · simp only [hf,Bool.false_eq_true,if_false] at ends
                  rw [← ends.2]
                  exact ⟨.nil,Nat.zero_le _⟩
                · simp only [hf,if_true] at ends
                  rw [← ends.1]
                  exact ⟨.cons edge .nil,by simp⟩
    rintro x m ⟨y,hy,p,small⟩
    have r : route x p.length := ⟨y,hy,p,rfl⟩
    obtain ⟨z,hz,P,Q,native,spatial,len,root,walk,located⟩ := tail x ⟨_,r⟩
    exact ⟨z,hz,P,Q,native,spatial,len.trans ((dist_le x _ r).trans small),root,walk,located⟩

open PisotSpec.Subst PisotSpec.OrderedResidueSupport

private theorem rail_reference_links_cons (a d : Axis) (c : Cover) (w : List Axis) :
    railReferenceLinks a c (d::w) =
      (if d = a then ∅ else {(c,d)}) ∪ railReferenceLinks a (c+step d) w := by
  classical
  have head : railOccurrenceEdge c (d::w) 0 = (c,d) := by
    simp [railOccurrenceEdge,exchangeOccurrence,cut,ab_nil]
  have tail (i : Fin w.length) :
      railOccurrenceEdge c (d::w) i.succ = railOccurrenceEdge (c+step d) w i := by
    have step_eq : (step d : Cover) = Pi.single d 1 := by
      funext e
      simp [Pi.single_apply]
    simp [railOccurrenceEdge,exchangeOccurrence,cut,List.take_succ_cons,ab_cons,step_eq,
      add_left_comm,add_comm]
  ext e
  simp only [railReferenceLinks,Finset.mem_union,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,eq⟩,sp⟩
    induction i using Fin.cases with
    | zero =>
      change railOccurrenceEdge c (d::w) 0 = e at eq
      rw [head] at eq
      subst e
      exact Or.inl (by simp [sp])
    | succ i =>
      exact Or.inr ⟨⟨i,(tail i).symm.trans eq⟩,sp⟩
  · rintro (h|⟨⟨i,eq⟩,sp⟩)
    · split at h
      · exact (Finset.notMem_empty _ h).elim
      · rename_i space
        obtain rfl : e = (c,d) := Finset.mem_singleton.mp h
        exact ⟨⟨0,head⟩,space⟩
    · exact ⟨⟨i.succ,(tail i).trans eq⟩,sp⟩

private theorem native_rail_addresses_union (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    (R S : Finset (Edge Cover)) :
    nativeRailAddresses a n N t (R ∪ S) =
      nativeRailAddresses a n N t R ∪ nativeRailAddresses a n N t S := by
  unfold nativeRailAddresses
  exact Finset.union_biUnion

private theorem projected_coordinate_val (n : Side) (c : Cover) (d : Axis)
    (h0 : 0 ≤ c d) (hn : c d < n.val) :
    ((exchangeTorusSite n c d).val:ℤ) = c d := by
  change (((c d : ZMod n.val).val : ℤ)) = c d
  rw [ZMod.val_intCast,Int.emod_eq_of_lt h0 hn]

private theorem cut_cons_rail (d : Axis) (w : List Axis) (i : ℕ) :
    cut (d::w) (i+1) = step d+cut w i := by
  have step_eq : (step d : Cover) = Pi.single d 1 := by
    funext e
    simp [Pi.single_apply]
  rw [step_eq]
  simp [cut,List.take_succ_cons,ab_cons,add_comm]

set_option maxHeartbeats 2000000 in
/-- The spatial part of a placed positive word is a simple rail.
Its native records retain the original occurrence clocks. Axial
steps remain in those clocks and do not contribute a spatial
parent. -/
theorem native_reference_rail_readout_counted (a : Axis) (n : Side) (N : ℕ)
    (t c : Cover) (w : List Axis)
    (chart : ∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val)
    (recorded : 0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) :
    ∃ (L : ℕ) (row : Fin (L+1) ↪ Row a n) (addr : Fin L → WilsonFreeHistoryLink N a n),
      row 0 = drop a (exchangeTorusSite n (t+c)) ∧
      (∀ j (d : Flat a), (t+c) d ≤ ((row j d).val:ℤ) ∧ ((row j d).val:ℤ) ≤ (t+c) d+ab w d) ∧
      (∀ i ≤ w.length, ∃ j, row j = drop a (exchangeTorusSite n (t+(c+cut w i)))) ∧
      (∀ j, (addr j).2.1 = row j.castSucc) ∧
      (∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ) ∧
      Finset.univ.image (fun j => ((addr j).1.succ,(addr j).2)) =
        nativeRailAddresses a n N t (railReferenceLinks a c w) ∧
      L = (w.filter fun d => d != a).length := by
  classical
  have nq (w : List Axis) (d : Axis) : 0 ≤ ab w d := Int.natCast_nonneg _
  induction w generalizing c with
  | nil =>
    let x := drop a (exchangeTorusSite n (t+c))
    let row : Fin 1 ↪ Row a n := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
    refine ⟨0,row,Fin.elim0,rfl,?_,?_,(fun j => Fin.elim0 j),(fun j => Fin.elim0 j),?_,by simp⟩
    · intro j d
      have coord := projected_coordinate_val n (t+c) d (chart d).1
        (by simpa only [ab_nil,Pi.zero_apply,add_zero] using (chart d).2)
      change (t+c) d ≤ ((exchangeTorusSite n (t+c) d).val:ℤ) ∧
        ((exchangeTorusSite n (t+c) d).val:ℤ) ≤ (t+c) d+ab ([] : List Axis) d
      rw [coord]
      exact ⟨le_rfl,by simp [ab_nil]⟩
    · intro i hi
      have eq : i = 0 := Nat.eq_zero_of_le_zero hi
      refine ⟨0,?_⟩
      change x = _
      simp [eq,x,cut,ab_nil]
    · simp [railReferenceLinks,nativeRailAddresses]
  | cons d w ih =>
    let b := t+c
    let c' := c+step d
    have move (j : Axis) : (t+c') j = b j+(if j = d then 1 else 0) := by
      simp [b,c',step_apply,eq_comm,add_assoc]
    have letters (j : Axis) : ab (d::w) j = ab w j+(if j = d then 1 else 0) := by
      rw [ab_cons]
      simp [Pi.single_apply,eq_comm,add_comm]
    have cap (j : Axis) : b j < n.val := by
      have h := (chart j).2
      have nonneg := nq (d::w) j
      change b j+ab (d::w) j < n.val at h
      omega
    have low (j : Axis) : b j ≤ (t+c') j := by
      rw [move]; split <;> omega
    have total (j : Axis) : (t+c') j+ab w j = b j+ab (d::w) j := by
      rw [move,letters]; ring
    have chart' (j : Axis) : 0 ≤ (t+c') j ∧ (t+c') j+ab w j < n.val :=
      ⟨(chart j).1.trans (low j), (total j).trans_lt (chart j).2⟩
    have record' : 0 < (t+c') a ∧ (t+c') a+ab w a ≤ N :=
      ⟨recorded.1.trans_le (low a),(total a).trans_le recorded.2⟩
    obtain ⟨L,row,addr,start,within,visits,hs,he,exactAddr,size⟩ := ih c' chart' record'
    have lap (i : ℕ) : c+cut (d::w) (i+1) = c'+cut w i := by
      rw [cut_cons_rail,add_assoc]
    have project : exchangeTorusSite n (t+c') = exchangeTorusSite n b+step d := by
      funext j
      by_cases h : j = d
      · rw [show exchangeTorusSite n (t+c') j = ((t+c') j : Per n) from rfl,move,if_pos h]
        simp [exchangeTorusSite,step_apply,h]
      · rw [show exchangeTorusSite n (t+c') j = ((t+c') j : Per n) from rfl,move,if_neg h]
        simp [exchangeTorusSite,step_apply,h]
    by_cases ax : d = a
    · have fst : row 0 = drop a (exchangeTorusSite n (t+c)) := by
        rw [start,project,ax]
        funext j
        simp [drop,j.property,b]
      refine ⟨L,row,addr,fst,?_,?_,hs,he,?_,by simpa [ax] using size⟩
      · intro j i
        exact ⟨(low i).trans (within j i).1,(within j i).2.trans_eq (total i)⟩
      · intro i hi
        cases i with
        | zero => exact ⟨0,by simpa [cut,ab_nil] using fst⟩
        | succ j => rw [lap]; exact visits j (by simpa using hi)
      · rw [rail_reference_links_cons,if_pos ax,Finset.empty_union]
        exact exactAddr
    · let x := exchangeTorusSite n b
      let y := drop a x
      let hdir : Flat a := ⟨d,ax⟩
      have yval (j : Flat a) : ((y j).val:ℤ) = b j :=
        projected_coordinate_val n b j (chart j).1 (cap j)
      have timeEq : ((x a).val:ℤ) = b a :=
        projected_coordinate_val n b a (chart a).1 (cap a)
      have fpos : 0 < (x a).val := by
        have pos : 0 < b a := recorded.1
        omega
      have room : (x a).val < N+1 := by
        have h : b a+ab (d::w) a ≤ N := recorded.2
        have z := nq (d::w) a
        omega
      let haddr : WilsonFreeHistoryLink N a n :=
        (⟨(x a).val-1,by omega⟩,(y,hdir))
      let a' : Fin (L+1) → WilsonFreeHistoryLink N a n := Fin.cons haddr addr
      have hlt (j : Fin (L+1)) : y ≠ row j := by
        intro eq
        have v : ((y hdir).val:ℤ) = ((row j hdir).val:ℤ) := congrArg (fun z : Row a n => ((z hdir).val:ℤ)) eq
        rw [yval] at v
        have h := (within j hdir).1
        rw [move,if_pos (rfl : hdir.val = d)] at h
        omega
      let r' : Fin (L+2) ↪ Row a n :=
        ⟨Fin.cons y row,by
          intro i j eq
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => rfl
            | succ j => exact (hlt j (by simpa only [Fin.cons_zero,Fin.cons_succ] using eq)).elim
          | succ i =>
            induction j using Fin.cases with
            | zero => exact (hlt i (by simpa only [Fin.cons_zero,Fin.cons_succ] using eq.symm)).elim
            | succ j => exact congrArg Fin.succ (row.injective (by simpa only [Fin.cons_succ] using eq))⟩
      refine ⟨L+1,r',a',rfl,?_,?_,?_,?_,?_,by simp [ax,size]⟩
      · intro j i
        induction j using Fin.cases with
        | zero => exact ⟨(yval i).ge,(yval i).le.trans (le_add_of_nonneg_right (nq _ _))⟩
        | succ j => exact ⟨(low i).trans (within j i).1,(within j i).2.trans_eq (total i)⟩
      · intro i hi
        cases i with
        | zero =>
          refine ⟨0,?_⟩
          change y = _
          simp [y,x,b,cut,ab_nil]
        | succ j =>
          rw [lap]
          obtain ⟨h,spot⟩ := visits j (by simpa using hi)
          exact ⟨h.succ,spot⟩
      · intro j
        induction j using Fin.cases with
        | zero => rfl
        | succ j =>
          have ix : j.succ.castSucc = j.castSucc.succ := (Fin.castSucc_succ j).symm
          change (addr j).2.1 = Fin.cons (α := fun _ : Fin (L+2) => Row a n) y row j.succ.castSucc
          simpa only [ix,Fin.cons_succ] using hs j
      · intro j
        induction j using Fin.cases with
        | zero =>
          change forward a y hdir = row 0
          rw [start,project]
          change forward a y hdir = drop a (x+step hdir.val)
          rw [show x = plane a (x a) y from (Slice.plane_from a x).symm,Slice.shift,Slice.dropped]
        | succ j => exact he j
      · have addr0 : ((haddr.1.succ,haddr.2) : PinnedLink N a n) =
            wilsonFineHistoryAddress (x,d) ax room := by
          exact Prod.ext (Fin.ext (by change (x a).val-1+1 = (x a).val; omega)) rfl
        rw [rail_reference_links_cons,if_neg ax,native_rail_addresses_union,← exactAddr]
        have actual : nativeRailAddresses a n N t {(c,d)} =
            {wilsonFineHistoryAddress (x,d) ax room} := by
          rw [nativeRailAddresses,Finset.singleton_biUnion]
          change (if space : d ≠ a then
            if r : (x a).val < N+1 then {wilsonFineHistoryAddress (x,d) space r} else ∅
            else ∅) = _
          rw [dif_pos ax,dif_pos room]
        rw [actual]
        ext e
        rw [Finset.mem_image,Finset.mem_union,Finset.mem_singleton,Finset.mem_image]
        constructor
        · rintro ⟨j,_,h⟩
          induction j using Fin.cases with
          | zero => exact Or.inl (h.symm.trans addr0)
          | succ j => exact Or.inr ⟨j,Finset.mem_univ _,h⟩
        · rintro (h|⟨j,hj,h⟩)
          · exact ⟨0,Finset.mem_univ _,addr0.trans h.symm⟩
          · exact ⟨j.succ,Finset.mem_univ _,h⟩

theorem native_reference_rail_readout (a : Axis) (n : Side) (N : ℕ)
    (t c : Cover) (w : List Axis)
    (chart : ∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val)
    (recorded : 0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) :
    ∃ (L : ℕ) (row : Fin (L+1) ↪ Row a n) (addr : Fin L → WilsonFreeHistoryLink N a n),
      row 0 = drop a (exchangeTorusSite n (t+c)) ∧
      (∀ j (d : Flat a), (t+c) d ≤ ((row j d).val:ℤ) ∧ ((row j d).val:ℤ) ≤ (t+c) d+ab w d) ∧
      (∀ i ≤ w.length, ∃ j, row j = drop a (exchangeTorusSite n (t+(c+cut w i)))) ∧
      (∀ j, (addr j).2.1 = row j.castSucc) ∧
      (∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ) ∧
      Finset.univ.image (fun j => ((addr j).1.succ,(addr j).2)) =
        nativeRailAddresses a n N t (railReferenceLinks a c w) := by
  obtain ⟨L,row,addr,start,shape,visits,source,target,addrs,_⟩ := native_reference_rail_readout_counted a n N t c w chart recorded
  exact ⟨L,row,addr,start,shape,visits,source,target,addrs⟩

/-- Every spatial occurrence is counted once on the native rail. -/
theorem native_reference_rail_card (a : Axis) (n : Side) (N : ℕ)
    (t c : Cover) (w : List Axis)
    (chart : ∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val)
    (recorded : 0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) :
    (nativeRailAddresses a n N t (railReferenceLinks a c w)).card = (w.filter fun d => d != a).length := by
  classical
  obtain ⟨L,row,addr,_,_,_,source,_,reads,size⟩ := native_reference_rail_readout_counted a n N t c w chart recorded
  have inj : Function.Injective (fun j : Fin L => ((addr j).1.succ,(addr j).2)) := by
    intro i j e
    have eq := congrArg (fun v : PinnedLink N a n => v.2.1) e
    change (addr i).2.1 = (addr j).2.1 at eq
    rw [source i,source j] at eq
    exact Fin.ext (congrArg (fun (x : Fin (L+1)) => x.val) (row.injective eq))
  rw [← reads,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,size]

private theorem native_projection_step (a : Axis) (n : Side) (x : Cover) (d : Flat a) :
    drop a (exchangeTorusSite n (x+step d.val)) =
      forward a (drop a (exchangeTorusSite n x)) d := by
  have plus : exchangeTorusSite n (x+step d.val) = exchangeTorusSite n x+step d.val := by
    funext i
    by_cases eq : d.val = i <;> simp [exchangeTorusSite,step_apply,eq]
  rw [plus]
  generalize exchangeTorusSite n x = y
  conv_lhs => rw [← Slice.plane_from a y,Slice.shift,Slice.dropped]

private theorem native_rail_box_step (a : Axis) (n : Side) (N : ℕ) (hn : 2 ≤ n.val)
    (t p x : Cover) (r : ℕ) (d : Flat a)
    (xmem : x ∈ railBoxVertices r p) (ymem : x+step d.val ∈ railBoxVertices r p)
    (time : x a = p a)
    (positive : 0 < (exchangeTorusSite n (t+p) a).val)
    (recorded : (exchangeTorusSite n (t+p) a).val < N+1) :
    (heldShellAddressGraph (nativeRailAddresses a n N t (railBoxLinks a r p))).Adj
      (drop a (exchangeTorusSite n (t+x))) (drop a (exchangeTorusSite n (t+(x+step d.val)))) := by
  let g := exchangeTorusSite n (t+x)
  let y := drop a g
  have clock : g a = exchangeTorusSite n (t+p) a := by
    simp only [g,exchangeTorusSite,Pi.add_apply,time]
  have early : (g a).val < N+1 := by rw [clock]; exact recorded
  have pos : 0 < (g a).val := by rw [clock]; exact positive
  let l : WilsonFreeHistoryLink N a n := (⟨(g a).val-1,by omega⟩,(y,d))
  have places : ((l.1.succ,l.2) : PinnedLink N a n) = wilsonFineHistoryAddress (g,d.val) d.property early := by
    exact Prod.ext (Fin.ext (by change (g a).val-1+1 = (g a).val; omega)) rfl
  have z := native_projection_step a n (t+x) d
  rw [add_assoc] at z
  have neq : y ≠ forward a y d := by
    intro e
    let _ : Fact (1 < n.val) := ⟨by omega⟩
    have val := congrFun e d
    let oneAt : Row a n := Pi.single d 1
    have one : oneAt d = 1 := by simp [oneAt]
    change y d = y d+oneAt d at val
    rw [one] at val
    exact one_ne_zero (add_left_cancel (show y d+1 = y d+0 by rw [add_zero,← val]))
  refine ⟨fun eq => neq (eq.trans z),l,?_,Or.inl ⟨rfl,z⟩⟩
  rw [places]
  apply Finset.mem_biUnion.mpr
  refine ⟨(x,d.val),?_,?_⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨xmem,Finset.mem_univ _⟩,d.property,ymem⟩
  · change wilsonFineHistoryAddress (g,d.val) d.property early ∈
      (if sp : d.val ≠ a then
        if tm : (g a).val < N+1 then {wilsonFineHistoryAddress (g,d.val) sp tm} else ∅
       else ∅)
    rw [dif_pos d.property,dif_pos early]
    exact Finset.mem_singleton_self _

set_option maxHeartbeats 1800000 in
/-- Every projected row of a marked cube can reach its reference
centre through actual links at the recorded centre slice. This
bound is independent of the rail length and uses all four
coordinates as an upper bound. -/
theorem native_rail_box_has_short_attachment (a : Axis) (n : Side) (N : ℕ) (hn : 2 ≤ n.val)
    (t p x : Cover) (r : ℕ) (member : x ∈ railBoxVertices r p)
    (positive : 0 < (exchangeTorusSite n (t+p) a).val)
    (recorded : (exchangeTorusSite n (t+p) a).val < N+1) :
    ∃ P : (heldShellAddressGraph (nativeRailAddresses a n N t (railBoxLinks a r p))).Walk
      (drop a (exchangeTorusSite n (t+x))) (drop a (exchangeTorusSite n (t+p))),
      P.length ≤ 4*r := by
  classical
  let G := heldShellAddressGraph (nativeRailAddresses a n N t (railBoxLinks a r p))
  let row (x : Cover) := drop a (exchangeTorusSite n (t+x))
  let cost (x : Cover) := ∑ d : Axis, (x d-p d).natAbs
  have route (y : Cover) (hy : y ∈ railBoxVertices r p) (time : y a = p a) :
      ∃ P : G.Walk (row y) (row p), P.length ≤ cost y := by
    induction k : cost y using Nat.strong_induction_on generalizing y with
    | h m ih =>
      by_cases eq : y = p
      · subst y
        exact ⟨.nil,Nat.zero_le _⟩
      · obtain ⟨d,ne⟩ : ∃ d : Axis, y d ≠ p d := by
          by_contra h
          push Not at h
          exact eq (funext h)
        have sp : d ≠ a := fun h => ne (h.symm ▸ time)
        let d' : Flat a := ⟨d,sp⟩
        let z : Cover := if y d < p d then y+step d else y-step d
        have other (i : Axis) (h : i ≠ d) : z i = y i := by
          by_cases b : y d < p d <;> simp [z,b,Pi.add_apply,Pi.sub_apply,step_apply,h]
        have here : z d = if y d < p d then y d+1 else y d-1 := by
          by_cases b : y d < p d <;> simp [z,b,Pi.add_apply,Pi.sub_apply]
        have zm : z ∈ railBoxVertices r p := by
          rw [mem_rail_box_vertices] at hy ⊢
          intro i
          by_cases q : i = d
          · subst i
            have bv := abs_le.mp (hy d)
            rw [abs_le,here]
            split <;> omega
          · rw [other i q]
            exact hy i
        have zt : z a = p a := (other a sp.symm).trans time
        have smaller : (z d-p d).natAbs+1 = (y d-p d).natAbs := by
          have q : |z d-p d|+1 = |y d-p d| := by
            by_cases order : y d < p d
            · rw [here,if_pos order,abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
              omega
            · rw [here,if_neg order,abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
              omega
          rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at q
          omega
        have dec : cost z+1 = cost y := by
          unfold cost
          have mem : d ∈ (Finset.univ : Finset Axis) := Finset.mem_univ _
          rw [← Finset.sum_erase_add _ _ mem,← Finset.sum_erase_add _ (fun i => (y i-p i).natAbs) mem]
          have same : (∑ i ∈ Finset.univ.erase d, (z i-p i).natAbs) =
              ∑ i ∈ Finset.univ.erase d, (y i-p i).natAbs := by
            exact Finset.sum_congr rfl (fun i hi => by rw [other i (Finset.mem_erase.mp hi).1])
          rw [same,add_assoc,smaller]
        have adj : G.Adj (row y) (row z) := by
          by_cases b : y d < p d
          · have step' : z = y+step d := if_pos b
            rw [step'] at zm ⊢
            exact native_rail_box_step a n N hn t p y r d' hy zm time positive recorded
          · have step' : z+step d = y := by dsimp [z]; rw [if_neg b,sub_add_cancel]
            have adj := native_rail_box_step a n N hn t p z r d' zm
              (show z+step d'.val ∈ railBoxVertices r p from step'.symm ▸ hy) zt positive recorded
            change G.Adj (row z) (row (z+step d)) at adj
            exact (step' ▸ adj).symm
        obtain ⟨P,small⟩ := ih (cost z) (by omega) z zm zt rfl
        exact ⟨.cons adj P,by rw [SimpleGraph.Walk.length_cons]; omega⟩
  let y : Cover := Function.update x a (p a)
  have sameRow : row x = row y := by
    funext j
    simp [row,y,drop,exchangeTorusSite,Function.update_of_ne j.property]
  have hy : y ∈ railBoxVertices r p := by
    rw [mem_rail_box_vertices] at member ⊢
    intro j
    by_cases h : j = a
    · subst j
      simp [y]
    · simpa only [y,Function.update_of_ne h] using member j
  have yt : y a = p a := Function.update_self _ _ _
  obtain ⟨P,pay⟩ := route y hy yt
  have cap : cost y ≤ 4*r := by
    unfold cost
    rw [show 4*r = ∑ _ : Axis, r by simp [Axis]]
    apply Finset.sum_le_sum
    intro d _
    have h := (mem_rail_box_vertices _ _ _).mp hy d
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  change ∃ P : G.Walk (row x) (row p), P.length ≤ 4*r
  rw [sameRow]
  exact ⟨P,pay.trans cap⟩

private theorem native_rail_addresses_mono (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    {B C : Finset (Edge Cover)} (sub : B ⊆ C) :
    nativeRailAddresses a n N t B ⊆ nativeRailAddresses a n N t C := by
  intro x hx
  obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨e,sub he,h⟩

private theorem held_row_graph_mono {R S : Finset (PinnedLink N a n)} (sub : R ⊆ S) :
    heldShellAddressGraph R ≤ heldShellAddressGraph S := by
  intro x y h
  obtain ⟨neq,v,held,side⟩ := h
  exact ⟨neq,v,sub held,side⟩

private theorem HeldShellForest.parent_address_roots {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (e : PinnedLink N a n) (on : e ∈ F.frameSupport) :
    F.rootVertex e.2.1 = F.rootVertex (forward a e.2.1 e.2.2) := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp on
  have depth := (Finset.mem_filter.mp hx).2
  have root : F.rootVertex x = F.rootVertex (F.parent x) := by
    rw [HeldShellForest.rootVertex,dif_neg depth]
  have ends := F.endpoints x depth
  dsimp only at ends
  change F.rootVertex (F.link x).2.1 =
    F.rootVertex (forward a (F.link x).2.1 (F.link x).2.2)
  cases go : F.forwardRead x
  · simp only [go,Bool.false_eq_true,if_false] at ends
    rw [← ends.1,← ends.2]
    exact root
  · simp only [go,if_true] at ends
    rw [← ends.2,← ends.1]
    exact root.symm

private theorem rail_cut_coordinate_bounds (w : List Axis) (i : ℕ) (d : Axis) :
    0 ≤ cut w i d ∧ cut w i d ≤ ab w d := by
  have plus := congrArg (fun v : List Axis => ab v d) (List.take_append_drop i w)
  rw [ab_append,Pi.add_apply] at plus
  have c : 0 ≤ ab (w.take i) d := Int.natCast_nonneg _
  have q : 0 ≤ ab (w.drop i) d := Int.natCast_nonneg _
  unfold cut
  exact ⟨c,by omega⟩

set_option maxHeartbeats 2200000 in
/-- Construct the common tree on the actual placed tube. Every
reference occurrence is retained. Each endpoint of any tube link
joins the reference tree through a bounded spatial tail, so the
two sheets have the same root. -/
theorem native_rail_tube_forest_indexed (a : Axis) (n : Side) (N r : ℕ)
    (hn : 2 ≤ n.val) (t c : Cover) (w v : List Axis)
    (chart : ∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val)
    (recorded : 0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) :
    let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
    let H := nativeRailAddresses a n N t (railReferenceLinks a c w)
    ∃ (F seed : HeldShellForest R) (L : ℕ) (row : Fin (L+1) ↪ Row a n)
      (addr : Fin L → WilsonFreeHistoryLink N a n) (root : Row a n),
      seed.frameSupport = H ∧ H ⊆ F.frameSupport ∧
      (∀ j, (addr j).2.1 = row j.castSucc) ∧
      (∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ) ∧
      (∀ j, ((addr j).1.succ,(addr j).2) ∈ R) ∧
      (∀ j : Fin L, seed.depth (row j.succ) = j.val+1 ∧
        seed.parent (row j.succ) = row j.castSucc ∧
        seed.link (row j.succ) = addr j ∧ seed.forwardRead (row j.succ) = true) ∧
      ∀ e ∈ R, ∀ x ∈ ({e.2.1,forward a e.2.1 e.2.2} : Finset (Row a n)),
        ∃ j : Fin (L+1), ∃ (P : Walk) (Q : List (ℕ × Step)),
          F.nativePath x = seed.nativePath (row j) ++ P ∧
          F.datedSpatialPath x = seed.datedSpatialPath (row j) ++ Q ∧
          Q.length ≤ 4*(r+1) ∧ F.rootVertex x = root ∧
          (∃ p : (heldShellAddressGraph R).Walk x (row j), p.length = Q.length) ∧
          datedReadsWithin R x Q Q.length := by
  classical
  intro R H
  obtain ⟨L,row,addr,_,_,visits,src,dst,actual⟩ :=
    native_reference_rail_readout a n N t c w chart recorded
  have HR : H ⊆ R := native_rail_addresses_mono _ _ _ _ Finset.subset_union_left
  have inside (j : Fin L) : wilsonShellInterior R (addr j) := by
    apply HR
    change ((addr j).1.succ,(addr j).2) ∈ nativeRailAddresses a n N t (railReferenceLinks a c w)
    rw [← actual]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have Npos : 0 < N := by
    have q : 0 ≤ ab w a := Int.natCast_nonneg _
    have dec := recorded.1
    have high := recorded.2
    omega
  let d : Flat a := ⟨a+1,by fin_cases a <;> decide⟩
  obtain ⟨seed,seedSupport,_,steps⟩ := held_forest_of_ordered_rail_indexed row addr src dst inside
    (show Nonempty (WilsonFreeHistoryLink N a n) from ⟨(⟨0,Npos⟩,0,d)⟩)
  have addresses : seed.frameSupport = H := seedSupport.trans actual
  let rail := Finset.univ.image row
  have en (e : PinnedLink N a n) (on : e ∈ H) :
      e.2.1 ∈ rail ∧ forward a e.2.1 e.2.2 ∈ rail := by
    change e ∈ nativeRailAddresses a n N t (railReferenceLinks a c w) at on
    rw [← actual] at on
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp on
    exact ⟨Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,(src j).symm⟩,
      Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,(dst j).symm⟩⟩
  have seedRows (x : Row a n) (dx : seed.depth x ≠ 0) : x ∈ rail ∧ seed.parent x ∈ rail := by
    have support : ((seed.link x).1.succ,(seed.link x).2) ∈ seed.frameSupport :=
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dx⟩,rfl⟩
    have both := en _ (addresses ▸ support)
    have ends := seed.endpoints x dx
    dsimp only at ends
    cases go : seed.forwardRead x
    · simp only [go,Bool.false_eq_true,if_false] at ends
      exact ⟨ends.2.symm ▸ both.1,ends.1.symm ▸ both.2⟩
    · simp only [go,if_true] at ends
      exact ⟨ends.2.symm ▸ both.2,ends.1.symm ▸ both.1⟩
  obtain ⟨F,kept,_,_,tail⟩ := seed.extend_along_rail rail R (subset_refl R) seedRows
  let root := seed.rootVertex (row 0)
  have oneRoot (j : Fin (L+1)) : seed.rootVertex (row j) = root := by
    apply Fin.induction (motive := fun j => seed.rootVertex (row j) = root) rfl _ j
    intro i ih
    have keep : ((addr i).1.succ,(addr i).2) ∈ seed.frameSupport := by
      rw [seedSupport]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have eq := seed.parent_address_roots _ keep
    change seed.rootVertex (addr i).2.1 = seed.rootVertex (forward a (addr i).2.1 (addr i).2.2) at eq
    rw [dst i,src i] at eq
    exact eq.symm.trans ih
  refine ⟨F,seed,L,row,addr,root,addresses,addresses ▸ kept,src,dst,inside,steps,?_⟩
  intro e he x hx
  have reach : ∃ y ∈ rail, ∃ p : (heldShellAddressGraph R).Walk x y, p.length ≤ 4*(r+1) := by
    by_cases literal : e ∈ H
    · have two := en e literal
      have on : x ∈ rail := by
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact two.1
        · obtain rfl := Finset.mem_singleton.mp h
          exact two.2
      exact ⟨x,on,.nil,Nat.zero_le _⟩
    · obtain ⟨z,hz,read⟩ := Finset.mem_biUnion.mp he
      have localOnly : z ∈ (railExceptionalIndices c w v).biUnion
          (fun i => railBoxLinks a (r+1) (railOccurrenceEdge c w i).1) := by
        exact (Finset.mem_union.mp hz).resolve_left
          (fun old => literal (Finset.mem_biUnion.mpr ⟨z,old,read⟩))
      obtain ⟨i,marked,box⟩ := Finset.mem_biUnion.mp localOnly
      let p := (railOccurrenceEdge c w i).1
      have begin : z.1 ∈ railBoxVertices (r+1) p := (Finset.mem_product.mp (Finset.mem_filter.mp box).1).1
      have last : z.1+step z.2 ∈ railBoxVertices (r+1) p := (Finset.mem_filter.mp box).2.2
      have space : z.2 ≠ a := (Finset.mem_filter.mp box).2.1
      have centre : p = c+cut w i := rfl
      have ctime : (t+p) a = (t+c) a+cut w i a := by rw [centre,← add_assoc]; rfl
      have val : ((exchangeTorusSite n (t+p) a).val:ℤ) = (t+p) a := by
        have b := rail_cut_coordinate_bounds w i a
        have h := chart a
        apply projected_coordinate_val <;> rw [ctime] <;> omega
      have posit : 0 < (exchangeTorusSite n (t+p) a).val := by
        have b := (rail_cut_coordinate_bounds w i a).1
        have h := recorded.1
        rw [ctime] at val
        omega
      have clock : (exchangeTorusSite n (t+p) a).val < N+1 := by
        have b := (rail_cut_coordinate_bounds w i a).2
        have h := recorded.2
        rw [ctime] at val
        omega
      let y := drop a (exchangeTorusSite n (t+p))
      have on : y ∈ rail := by
        obtain ⟨j,q⟩ := visits i i.isLt.le
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,q⟩
      have rsub : nativeRailAddresses a n N t (railBoxLinks a (r+1) p) ⊆ R :=
        native_rail_addresses_mono _ _ _ _ (fun l hl =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,marked,hl⟩))
      have eaddr : e.2.1 = drop a (exchangeTorusSite n (t+z.1)) ∧ e.2.2.val = z.2 := by
        let l : Edge (Site n) := (exchangeTorusSite n (t+z.1),z.2)
        change e ∈ (if s : l.2 ≠ a then
          if h : (l.1 a).val < N+1 then {wilsonFineHistoryAddress l s h} else ∅ else ∅) at read
        have sp : l.2 ≠ a := space
        rw [dif_pos sp] at read
        by_cases tm : (l.1 a).val < N+1
        · rw [dif_pos tm] at read
          obtain rfl := Finset.mem_singleton.mp read
          exact ⟨rfl,rfl⟩
        · rw [dif_neg tm] at read
          exact (Finset.notMem_empty _ read).elim
      have ends : x = drop a (exchangeTorusSite n (t+z.1)) ∨
          x = drop a (exchangeTorusSite n (t+(z.1+step z.2))) := by
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact Or.inl eaddr.1
        · obtain rfl := Finset.mem_singleton.mp h
          have pass := native_projection_step a n (t+z.1) e.2.2
          rw [eaddr.2,add_assoc,← eaddr.1] at pass
          exact Or.inr pass.symm
      have fromCube (q : Cover) (hq : q ∈ railBoxVertices (r+1) p) :
          ∃ P : (heldShellAddressGraph R).Walk (drop a (exchangeTorusSite n (t+q))) y,
            P.length ≤ 4*(r+1) := by
        obtain ⟨P,small⟩ := native_rail_box_has_short_attachment a n N hn t p q (r+1) hq posit clock
        exact ⟨P.mapLe (held_row_graph_mono rsub),by rwa [SimpleGraph.Walk.length_mapLe]⟩
      refine ⟨y,on,?_⟩
      rcases ends with rfl|rfl
      · exact fromCube _ begin
      · exact fromCube _ last
  obtain ⟨y,hy,P,Q,p,q,len,qroot,path,located⟩ := tail x (4*(r+1)) reach
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨j,P,Q,p,q,len,qroot.trans (oneRoot j),path,located⟩

theorem native_rail_tube_forest (a : Axis) (n : Side) (N r : ℕ)
    (hn : 2 ≤ n.val) (t c : Cover) (w v : List Axis)
    (chart : ∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val)
    (recorded : 0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) :
    let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
    let H := nativeRailAddresses a n N t (railReferenceLinks a c w)
    ∃ (F seed : HeldShellForest R) (rail : Finset (Row a n)) (root : Row a n),
      seed.frameSupport = H ∧ H ⊆ F.frameSupport ∧
      ∀ e ∈ R, ∀ x ∈ ({e.2.1,forward a e.2.1 e.2.2} : Finset (Row a n)),
        ∃ y ∈ rail, ∃ (P : Walk) (Q : List (ℕ × Step)),
          F.nativePath x = seed.nativePath y ++ P ∧
          F.datedSpatialPath x = seed.datedSpatialPath y ++ Q ∧
          Q.length ≤ 4*(r+1) ∧ F.rootVertex x = root := by
  classical
  intro R H
  obtain ⟨F,seed,L,row,addr,root,seedSupport,held,_,_,_,_,tails⟩ :=
    native_rail_tube_forest_indexed a n N r hn t c w v chart recorded
  refine ⟨F,seed,Finset.univ.image row,root,seedSupport,held,?_⟩
  intro e he x hx
  obtain ⟨j,P,Q,p,q,l,rt,_,_⟩ := tails e he x hx
  exact ⟨row j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,P,Q,p,q,l,rt⟩

/-- Spatial taxicab distance in the recorded integer chart. -/
def nativeRowDistance (x y : Row a n) : ℤ :=
  ∑ d : Flat a, |((x d).val:ℤ)-(y d).val|

private theorem native_row_distance_symm (x y : Row a n) :
    nativeRowDistance x y = nativeRowDistance y x := by
  unfold nativeRowDistance
  exact Finset.sum_congr rfl fun d _ => abs_sub_comm _ _

private theorem native_row_distance_triangle (x y z : Row a n) :
    nativeRowDistance x z ≤ nativeRowDistance x y+nativeRowDistance y z := by
  unfold nativeRowDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => abs_sub_le _ _ _

/-- The recorded positive step is one step in the lifted chart. -/
def NativeStepInChart (e : Tile a n) : Prop :=
  ∀ d : Flat a, (((forward a e.1 e.2) d).val:ℤ) =
    (e.1 d).val + if d = e.2 then 1 else 0

private theorem native_step_distance (e : Tile a n) (ok : NativeStepInChart e) :
    nativeRowDistance e.1 (forward a e.1 e.2) = 1 := by
  unfold nativeRowDistance
  have eq (d : Flat a) : |((e.1 d).val:ℤ)-((forward a e.1 e.2) d).val| =
      if d = e.2 then 1 else 0 := by
    rw [ok]
    split
    · rw [show ((e.1 d).val:ℤ)-((e.1 d).val+1) = -1 by ring,abs_neg,abs_one]
    · simp
  simp_rw [eq]
  simp

private theorem held_row_walk_distance_le {R : Finset (PinnedLink N a n)}
    (straight : ∀ e ∈ R, NativeStepInChart e.2)
    {x y : Row a n} (p : (heldShellAddressGraph R).Walk x y) :
    nativeRowDistance x y ≤ (p.length:ℤ) := by
  induction p with
  | nil => simp [nativeRowDistance]
  | @cons u v w adj p ih =>
    obtain ⟨_,l,ml,side⟩ := adj
    have one := native_step_distance l.2 (straight _ ml)
    have first : nativeRowDistance u v = 1 := by
      rcases side with h|h
      · simpa only [h.1,h.2] using one
      · rw [h.1,h.2,native_row_distance_symm]
        exact one
    change nativeRowDistance u w ≤ ((p.length+1:ℕ):ℤ)
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact (native_row_distance_triangle _ _ _).trans (add_le_add first.le ih)

private theorem mem_native_rail_addresses
    (a : Axis) (n : Side) (N : ℕ) (t : Cover) {T : Finset (Edge Cover)}
    {e : PinnedLink N a n} (he : e ∈ nativeRailAddresses a n N t T) :
    ∃ l ∈ T,
      e.1.val = (exchangeTorusSite n (t+l.1) a).val ∧
      e.2.1 = drop a (exchangeTorusSite n (t+l.1)) ∧ e.2.2.val = l.2 := by
  obtain ⟨l,hl,h⟩ := Finset.mem_biUnion.mp he
  refine ⟨l,hl,?_⟩
  dsimp only at h
  split at h
  · split at h
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨rfl,rfl,rfl⟩
    · exact (Finset.notMem_empty _ h).elim
  · exact (Finset.notMem_empty _ h).elim

/-- Each native address in a padded placement is genuinely a unit
move in the chart, including addresses in the exceptional boxes. -/
theorem native_rail_addresses_in_chart (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    (T : Finset (Edge Cover))
    (chart : ∀ l ∈ T, ∀ d : Flat a, 0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val) :
    ∀ e ∈ nativeRailAddresses a n N t T, NativeStepInChart e.2 := by
  intro e he d
  obtain ⟨k,hk,_,addr,dir⟩ := mem_native_rail_addresses a n N t he
  let q := t+k.1
  let v := e.2.2
  have pre := projected_coordinate_val n q d (chart k hk d).1
    (lt_of_lt_of_le (by omega : q d < q d+1) (chart k hk d).2.le)
  have next : (q+(step v.val:Cover)) d.val = q d+if d = v then 1 else 0 := by
    have p : d.val = v.val ↔ d = v :=
      ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩
    simp only [Pi.add_apply,step_apply,p]
  have nl : 0 ≤ (q+(step v.val:Cover)) d.val := by
    rw [next]
    have h := (chart k hk d).1
    split <;> omega
  have nu : (q+(step v.val:Cover)) d.val < n.val := by
    rw [next]
    have h : q d+1 < n.val := (chart k hk d).2
    split <;> omega
  have post := projected_coordinate_val n (q+step v.val) d nl nu
  have place : forward a e.2.1 e.2.2 = drop a (exchangeTorusSite n (q+step v.val)) :=
    addr.symm ▸ (native_projection_step a n q v).symm
  rw [place,addr]
  change ((exchangeTorusSite n (q+step v.val) d).val:ℤ) =
    ((exchangeTorusSite n q d).val:ℤ)+if d = v then 1 else 0
  rw [pre,post,next]

private theorem native_row_distance_projected (a : Axis) (n : Side) (t x y : Cover)
    (xchart : ∀ d : Flat a, 0 ≤ (t+x) d ∧ (t+x) d < n.val)
    (ychart : ∀ d : Flat a, 0 ≤ (t+y) d ∧ (t+y) d < n.val) :
    nativeRowDistance (drop a (exchangeTorusSite n (t+x))) (drop a (exchangeTorusSite n (t+y))) =
      railSpatialDistance a x y := by
  classical
  unfold nativeRowDistance railSpatialDistance
  let f : Flat a ↪ Axis := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : Finset.univ.erase a = (Finset.univ : Finset (Flat a)).map f := by
    ext d
    rw [Finset.mem_erase,Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨d,h.1⟩,Finset.mem_univ _,rfl⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨j.property,Finset.mem_univ _⟩
  rw [eq,Finset.sum_map]
  exact Finset.sum_congr rfl fun d _ => by
    change |((exchangeTorusSite n (t+x) d).val:ℤ)-((exchangeTorusSite n (t+y) d).val:ℤ)| =
      |x d-y d|
    rw [projected_coordinate_val n _ _ (xchart d).1 (xchart d).2,
      projected_coordinate_val n _ _ (ychart d).1 (ychart d).2]
    congr 1
    simp only [Pi.add_apply]
    ring

private theorem ordered_rail_row_distance {L : ℕ}
    (row : Fin (L+1) → Row a n) (addr : Fin L → Tile a n)
    (src : ∀ j, (addr j).1 = row j.castSucc)
    (dst : ∀ j, forward a (addr j).1 (addr j).2 = row j.succ)
    (chart : ∀ j, NativeStepInChart (addr j))
    (i j : Fin (L+1)) (ij : i ≤ j) :
    nativeRowDistance (row i) (row j) = ((j.val-i.val:ℕ):ℤ) := by
  classical
  have step (j : Fin L) (d : Flat a) : ((row j.succ d).val:ℤ) =
      (row j.castSucc d).val+(if d = (addr j).2 then 1 else 0) := by
    have h := chart j d
    rwa [dst j,src j] at h
  have mono (d : Flat a) : Monotone (fun i : Fin (L+1) => ((row i d).val:ℤ)) := by
    refine Fin.monotone_iff_le_succ.mpr fun j => ?_
    change ((row j.castSucc d).val:ℤ) ≤ (row j.succ d).val
    rw [step]
    split <;> omega
  let rank (x : Row a n) : ℤ := ∑ d : Flat a, (x d).val
  have size (j : Fin (L+1)) : rank (row j) = rank (row 0)+(j.val:ℤ) := by
    apply Fin.induction (motive := fun j => rank (row j) = rank (row 0)+(j.val:ℤ))
    · simp
    · intro k ih
      have hop : rank (row k.succ) = rank (row k.castSucc)+1 := by
        unfold rank
        simp_rw [step k]
        rw [Finset.sum_add_distrib]
        simp
      rw [hop,ih]
      simp [Fin.val_succ,add_assoc]
  have eq (d : Flat a) : |((row i d).val:ℤ)-(row j d).val| =
      (row j d).val-((row i d).val:ℤ) := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (mono d ij))]
  unfold nativeRowDistance
  simp_rw [eq]
  rw [Finset.sum_sub_distrib]
  change rank (row j)-rank (row i) = _
  rw [size j,size i]
  have le : i.val ≤ j.val := ij
  omega

set_option maxHeartbeats 1500000 in
/-- The intervening spine segment retains every chronological tag
and its distance to the start row. Its length is exactly the
difference between the two spatial rail indices. -/
private theorem ordered_rail_dated_segment
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    {L : ℕ} (row : Fin (L+1) ↪ Row a n)
    (addr : Fin L → WilsonFreeHistoryLink N a n)
    (src : ∀ j, (addr j).2.1 = row j.castSucc)
    (dst : ∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ)
    (recorded : ∀ j, ((addr j).1.succ,(addr j).2) ∈ R)
    (next : ∀ j : Fin L, F.depth (row j.succ) = j.val+1 ∧
        F.parent (row j.succ) = row j.castSucc ∧
        F.link (row j.succ) = addr j ∧ F.forwardRead (row j.succ) = true)
    (j i : Fin (L+1)) (ij : i ≤ j) :
    ∃ Q : List (ℕ × Step),
      F.datedSpatialPath (row j) = F.datedSpatialPath (row i) ++ Q ∧
      Q.length = j.val-i.val ∧
      (∃ p : (heldShellAddressGraph R).Walk (row i) (row j), p.length = Q.length) ∧
      datedReadsWithin R (row i) Q Q.length := by
  induction j using Fin.induction with
  | zero =>
    have eq : i = 0 := Fin.le_zero_iff.mp ij
    subst i
    exact ⟨[],by simp,by simp,⟨.nil,rfl⟩,fun _ q => (List.not_mem_nil q).elim⟩
  | succ k ih =>
    by_cases h : i = k.succ
    · subst i
      exact ⟨[],by simp,by simp,⟨.nil,rfl⟩,fun _ q => (List.not_mem_nil q).elim⟩
    · have lt : i < k.succ := lt_of_le_of_ne ij h
      have ile : i ≤ k.castSucc := by
        change i.val ≤ k.val
        have h' : i.val < k.val+1 := lt
        omega
      obtain ⟨Q,q,len,⟨p,plen⟩,near⟩ := ih ile
      let l := addr k
      let d : ℕ × Step := (l.1.val+1,posDir l.2.2.val)
      have ne : k.castSucc ≠ k.succ := by
        intro h
        have h' : k.val = k.val+1 := congrArg Fin.val h
        omega
      have edge : (heldShellAddressGraph R).Adj (row k.castSucc) (row k.succ) :=
        ⟨fun he => ne (row.injective he),
          l,recorded k,Or.inl ⟨(src k).symm,(dst k).symm⟩⟩
      refine ⟨Q++[d],?_,?_,⟨p.append (.cons edge .nil),?_⟩,?_⟩
      · obtain ⟨dk,par,link,sense⟩ := next k
        have ne : F.depth (row k.succ) ≠ 0 := by omega
        rw [HeldShellForest.datedSpatialPath.eq_1 F (row k.succ),dif_neg ne,par,link,sense]
        simp only [if_true]
        rw [q,List.append_assoc]
      · simp only [List.length_append,List.length_singleton,len,Fin.val_succ,Fin.val_castSucc]
        have hle : i.val ≤ k.val := ile
        omega
      · simp [plen]
      · intro e he
        rcases List.mem_append.mp he with old|head
        · obtain ⟨v,hv,date,dir,p',small⟩ := near e old
          exact ⟨v,hv,date,dir,p',by simpa using small.trans (Nat.le_succ _)⟩
        · obtain rfl := List.mem_singleton.mp head
          refine ⟨(l.1.succ,l.2),recorded k,rfl,rfl,?_⟩
          rw [src k]
          exact ⟨p,by simp [plen]⟩

private theorem dated_reads_within_distance {R : Finset (PinnedLink N a n)} (x : Row a n)
    (D : List (ℕ × Step)) (M : ℕ) (h : datedReadsWithin R x D M)
    (straight : ∀ e ∈ R, NativeStepInChart e.2) :
    ∀ q ∈ D, ∃ e ∈ R, e.1.val = q.1 ∧ nativeRowDistance x e.2.1 ≤ (M:ℤ) := by
  intro q hq
  obtain ⟨e,he,clock,_,p,plen⟩ := h q hq
  exact ⟨e,he,clock,(held_row_walk_distance_le straight p).trans (by exact_mod_cast plen)⟩

set_option maxHeartbeats 1500000 in
private theorem assemble_ordered_rail_tails
    {R : Finset (PinnedLink N a n)} (F seed : HeldShellForest R)
    {L : ℕ} (row : Fin (L+1) ↪ Row a n) (addr : Fin L → WilsonFreeHistoryLink N a n)
    (src : ∀ j, (addr j).2.1 = row j.castSucc)
    (dst : ∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ)
    (recLink : ∀ j, ((addr j).1.succ,(addr j).2) ∈ R)
    (record : ∀ j : Fin L, seed.depth (row j.succ) = j.val+1 ∧
        seed.parent (row j.succ) = row j.castSucc ∧
        seed.link (row j.succ) = addr j ∧ seed.forwardRead (row j.succ) = true)
    (straight : ∀ e ∈ R, NativeStepInChart e.2)
    (G : ℕ) (x y : Row a n) (xy : nativeRowDistance x y = 1) (i j : Fin (L+1)) (ij : i ≤ j)
    (A B : List (ℕ × Step))
    (aRead : F.datedSpatialPath x = seed.datedSpatialPath (row i) ++ A)
    (bRead : F.datedSpatialPath y = seed.datedSpatialPath (row j) ++ B)
    (aLen : A.length ≤ G) (bLen : B.length ≤ G)
    (aWalk : ∃ p : (heldShellAddressGraph R).Walk x (row i), p.length = A.length)
    (bWalk : ∃ p : (heldShellAddressGraph R).Walk y (row j), p.length = B.length)
    (aNear : datedReadsWithin R x A A.length) (bNear : datedReadsWithin R y B B.length) :
    ∃ P X Y : List (ℕ × Step),
      F.datedSpatialPath x = P++X ∧ F.datedSpatialPath y = P++Y ∧
      X.length+Y.length ≤ 4*G+1 ∧
      ∀ q ∈ X++Y, ∃ e ∈ R, e.1.val = q.1 ∧ nativeRowDistance x e.2.1 ≤ ((3*G+1:ℕ):ℤ) := by
  obtain ⟨S,readS,lenS,_,nearS⟩ :=
    ordered_rail_dated_segment seed row addr src dst recLink record j i ij
  have spine := ordered_rail_row_distance row (fun k => (addr k).2) src dst
    (fun k => straight _ (recLink k)) i j ij
  obtain ⟨p,pa⟩ := aWalk
  obtain ⟨q,qb⟩ := bWalk
  have da := held_row_walk_distance_le straight p
  have db := held_row_walk_distance_le straight q
  rw [pa] at da
  rw [qb] at db
  have viaX := native_row_distance_triangle (row i) x (row j)
  have viaY := native_row_distance_triangle x y (row j)
  have fromI := native_row_distance_symm (row i) x
  have sLen : S.length ≤ 2*G+1 := by
    rw [lenS,← Int.ofNat_le,← spine]
    omega
  refine ⟨seed.datedSpatialPath (row i),A,S++B,aRead,?_,?_,?_⟩
  · rw [bRead,readS,List.append_assoc]
  · simp only [List.length_append]
    omega
  · intro f hf
    rw [List.mem_append,List.mem_append] at hf
    rcases hf with ha|hs|hb
    · obtain ⟨e,he,date,dist⟩ := dated_reads_within_distance x A A.length aNear straight f ha
      exact ⟨e,he,date,by omega⟩
    · obtain ⟨e,he,date,dist⟩ := dated_reads_within_distance (row i) S S.length nearS straight f hs
      have triangle := native_row_distance_triangle x (row i) e.2.1
      exact ⟨e,he,date,by omega⟩
    · obtain ⟨e,he,date,dist⟩ := dated_reads_within_distance y B B.length bNear straight f hb
      have triangle := native_row_distance_triangle x y e.2.1
      exact ⟨e,he,date,by omega⟩

set_option maxHeartbeats 1800000 in
/-- The two tails of a placed tube edge leave the reference
rail through bounded spatial paths. The intervening positive
spine section has exactly its projected taxicab length. -/
theorem native_rail_tube_dated_returns (a : Axis) (n : Side) (N r : ℕ)
    (hn : 2 ≤ n.val) (t c : Cover) (w v : List Axis)
    (chart : ∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val)
    (recorded : 0 < (t+c) a ∧ (t+c) a+ab w a ≤ N)
    (tubeChart : ∀ l ∈ railTubeLinks a r c w v, ∀ d : Flat a,
      0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val) :
    let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
    let H := nativeRailAddresses a n N t (railReferenceLinks a c w)
    let G := 4*(r+1)
    ∃ F : HeldShellForest R, H ⊆ F.frameSupport ∧
      ∀ e ∈ R, F.rootVertex e.2.1 = F.rootVertex (forward a e.2.1 e.2.2) ∧
        ∃ P X Y : List (ℕ × Step),
          F.datedSpatialPath e.2.1 = P++X ∧
          F.datedSpatialPath (forward a e.2.1 e.2.2) = P++Y ∧
          X.length+Y.length ≤ 4*G+1 ∧
          ∀ q ∈ X++Y, ∃ f ∈ R, f.1.val = q.1 ∧ nativeRowDistance e.2.1 f.2.1 ≤ ((3*G+2:ℕ):ℤ) := by
  classical
  intro R H G
  have straight : ∀ e ∈ R, NativeStepInChart e.2 :=
    native_rail_addresses_in_chart a n N t _ tubeChart
  obtain ⟨F,seed,L,row,addr,root,_,held,src,dst,recLink,record,tails⟩ :=
    native_rail_tube_forest_indexed a n N r hn t c w v chart recorded
  refine ⟨F,held,?_⟩
  intro e he
  let x := e.2.1
  let y := forward a e.2.1 e.2.2
  obtain ⟨i,_,A,_,aRead,aLen,aRoot,aWalk,aNear⟩ := tails e he x (by simp [x])
  obtain ⟨j,_,B,_,bRead,bLen,bRoot,bWalk,bNear⟩ := tails e he y (by simp [y])
  refine ⟨aRoot.trans bRoot.symm,?_⟩
  have xy : nativeRowDistance x y = 1 := native_step_distance e.2 (straight e he)
  rcases le_total i j with order|order
  · obtain ⟨P,X,Y,p,q,cap,near⟩ := assemble_ordered_rail_tails F seed row addr src dst recLink record
      straight G x y xy i j order A B aRead bRead aLen bLen aWalk bWalk aNear bNear
    refine ⟨P,X,Y,p,q,cap,?_⟩
    intro f hf
    obtain ⟨k,hk,clock,dist⟩ := near f hf
    refine ⟨k,hk,clock,?_⟩
    change nativeRowDistance x k.2.1 ≤ ((3*G+2:ℕ):ℤ)
    omega
  · have yx : nativeRowDistance y x = 1 := (native_row_distance_symm y x).trans xy
    obtain ⟨P,Y,X,q,p,cap,near⟩ := assemble_ordered_rail_tails F seed row addr src dst recLink record
      straight G y x yx j i order B A bRead aRead bLen aLen bWalk aWalk bNear aNear
    refine ⟨P,X,Y,p,q,by omega,?_⟩
    intro f hf
    have switch : f ∈ Y++X := by simpa only [List.mem_append,or_comm] using hf
    obtain ⟨k,hk,clock,dist⟩ := near f switch
    have h := native_row_distance_triangle x y k.2.1
    refine ⟨k,hk,clock,?_⟩
    change nativeRowDistance x k.2.1 ≤ ((3*G+2:ℕ):ℤ)
    omega

theorem HeldShellForest.on_frame_support_dated_path {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (x : Row a n) :
    F.onFrameSupport.datedSpatialPath x = F.datedSpatialPath x := by
  induction k : F.depth x using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rw [HeldShellForest.datedSpatialPath.eq_1 F.onFrameSupport x,HeldShellForest.datedSpatialPath.eq_1 F x]
    by_cases h : F.depth x = 0
    · rw [dif_pos (show F.onFrameSupport.depth x = 0 from h),dif_pos h]
    · rw [dif_neg (show F.onFrameSupport.depth x ≠ 0 from h),dif_neg h]
      rw [show F.onFrameSupport.parent x = F.parent x from rfl]
      rw [ih _ (k ▸ F.parent_lt x h) (F.parent x) rfl]
      rfl

theorem HeldShellForest.on_frame_support_root {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (x : Row a n) :
    F.onFrameSupport.rootVertex x = F.rootVertex x := by
  induction k : F.depth x using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rw [HeldShellForest.rootVertex.eq_1 F.onFrameSupport x,HeldShellForest.rootVertex.eq_1 F x]
    by_cases h : F.depth x = 0
    · rw [dif_pos (show F.onFrameSupport.depth x = 0 from h),dif_pos h]
    · rw [dif_neg (show F.onFrameSupport.depth x ≠ 0 from h),dif_neg h]
      exact ih _ (k ▸ F.parent_lt x h) (F.parent x) rfl

private theorem recorded_clock_span_of_rail_tube
    (a : Axis) (n : Side) (N r : ℕ) (t c : Cover) (w z : List Axis) (D K : ℕ)
    (span : ∀ x ∈ railTubeLinks a r c w z, ∀ y ∈ railTubeLinks a r c w z,
      railSpatialDistance a x.1 y.1 ≤ D → |x.1 a-y.1 a| ≤ (K:ℤ))
    (padding : ∀ l ∈ railTubeLinks a r c w z, ∀ d : Axis,
      0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val)
    (e f : PinnedLink N a n)
    (he : e ∈ nativeRailAddresses a n N t (railTubeLinks a r c w z))
    (hf : f ∈ nativeRailAddresses a n N t (railTubeLinks a r c w z))
    (close : nativeRowDistance e.2.1 f.2.1 ≤ (D:ℤ)) :
    |(e.1.val:ℤ)-f.1.val| ≤ (K:ℤ) := by
  obtain ⟨x,hx,xe,xaddr,_⟩ := mem_native_rail_addresses a n N t he
  obtain ⟨y,hy,yf,yaddr,_⟩ := mem_native_rail_addresses a n N t hf
  have bound (l : Edge Cover) (hl : l ∈ railTubeLinks a r c w z) (d : Axis) :
      0 ≤ (t+l.1) d ∧ (t+l.1) d < n.val :=
    ⟨(padding l hl d).1,(lt_add_one _).trans (padding l hl d).2⟩
  rw [xaddr,yaddr,native_row_distance_projected a n t x.1 y.1
    (fun d => bound x hx d) (fun d => bound y hy d)] at close
  have time := span x hx y hy close
  rw [xe,yf,projected_coordinate_val n _ _ (bound x hx a).1 (bound x hx a).2,
    projected_coordinate_val n _ _ (bound y hy a).1 (bound y hy a).2]
  rw [show (t+x.1) a-(t+y.1) a = x.1 a-y.1 a by simp only [Pi.add_apply]; ring]
  exact time

set_option maxHeartbeats 2300000 in
/-- The spatial and temporal rail spans bound the dated tails of
every placed tube address before choosing any physical cut. -/
theorem pisot_rail_tube_uniform_dated_returns (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Axis → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) :
    ∃ K depth : ℕ, ∀ m ≥ depth, ∀ u v : List Axis, ∀ (t c : Cover) (n : Side) (N : ℕ),
      let w := u.flatMap (sigma.iter m)
      (inside : N < n.val) → (hn : 2 ≤ n.val) →
      (∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val) →
      (0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) →
      (∀ l ∈ railTubeLinks a r c w v, ∀ d : Axis, 0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val) →
      let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
      ∃ F : HeldShellForest R,
        nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ F.frameSupport ∧
        ∀ e ∈ R, F.onFrameSupport.rootVertex e.2.1 =
            F.onFrameSupport.rootVertex (forward a e.2.1 e.2.2) ∧
          ∃ P X Y : List (ℕ × Step),
            F.onFrameSupport.datedSpatialPath e.2.1 = P++X ∧
            F.onFrameSupport.datedSpatialPath (forward a e.2.1 e.2.2) = P++Y ∧
            (datedLinkReturn e X Y).length ≤ K := by
  obtain ⟨L,depth,_,span⟩ := pisot_rail_tube_time_span sigma pisot irr lengths a
  let G := 4*(r+1)
  let D := 3*G+2
  let T := 2*(r+1)+L*(D+8*(r+1)+1)
  let M := 4*G+1
  let K := M+1+(M+2)*(2*T)
  refine ⟨K,depth,fun m hm u v t c n N => ?_⟩
  intro w inside hn chart recorded padding R
  obtain ⟨F,kept,returns⟩ := native_rail_tube_dated_returns a n N r hn t c w v chart recorded
    (fun l hl d => padding l hl d)
  refine ⟨F,kept,?_⟩
  intro e he
  obtain ⟨root,P,X,Y,source,target,long,near⟩ := returns e he
  let lo := e.1.val-T
  let hi := e.1.val+T
  have window (q : ℕ × Step) (hq : q ∈ X++Y) : lo ≤ q.1 ∧ q.1 ≤ hi := by
    obtain ⟨f,hf,time,close⟩ := near q hq
    have dated := recorded_clock_span_of_rail_tube a n N r t c w v D T
      (span m hm u v c r D) padding e f he hf close
    rw [time,abs_le] at dated
    dsimp [lo,hi]
    omega
  have short : (datedLinkReturn e X Y).length ≤ K := by
    have wordBound := dated_link_return_length_le e X Y (lo := lo) (hi := hi)
      (by dsimp [lo]; omega) (by dsimp [hi]; omega)
      (fun q hq => window q (List.mem_append_left _ hq))
      (fun q hq => window q (List.mem_append_right _ hq))
    have width : hi-lo ≤ 2*T := by dsimp [hi,lo]; omega
    have len : X.length+Y.length+2 ≤ M+2 := Nat.add_le_add_right long _
    exact wordBound.trans (add_le_add (Nat.add_le_add_right long _) (Nat.mul_le_mul len width))
  have roots : F.onFrameSupport.rootVertex e.2.1 =
      F.onFrameSupport.rootVertex (forward a e.2.1 e.2.2) := by
    simpa only [F.on_frame_support_root] using root
  exact ⟨roots,P,X,Y,(F.on_frame_support_dated_path _).trans source,
    (F.on_frame_support_dated_path _).trans target,short⟩

/-- The common dated returns pay for each actual edited link.
The bound is uniform in the depth and the full Wilson coupling. -/
theorem pisot_rail_tube_uniform_edit_charge (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Axis → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) :
    ∃ K depth : ℕ, ∀ m ≥ depth, ∀ u v : List Axis, ∀ (t c : Cover) (n : Side) (N : ℕ),
      let w := u.flatMap (sigma.iter m)
      (inside : N < n.val) → (hn : 2 ≤ n.val) →
      (∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val) →
      (0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) →
      (∀ l ∈ railTubeLinks a r c w v, ∀ d : Axis, 0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val) →
      let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
      ∃ F : HeldShellForest R,
        nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ F.frameSupport ∧
        ∀ e ∈ R, K+2 ≤ e.1.val → e.1.val+K < N →
          ∀ (E : Finset (PinnedLink N a n)), e ∈ E → ∀ {β : ℝ}, 1 ≤ β →
            β*(∫ z,(framedMaskChord F.frameSupport E F.onFrameSupport.frame e z)^2
              ∂wilsonStationaryPairPathLaw β N) ≤ 32*(K:ℝ)^4*wilsonVacuumLocalThermalConstant a := by
  obtain ⟨K,depth,placed⟩ := pisot_rail_tube_uniform_dated_returns sigma pisot irr lengths a r
  refine ⟨K,depth,fun m hm u v t c n N => ?_⟩
  intro w inside hn chart recorded padding R
  obtain ⟨F,held,returns⟩ := placed m hm u v t c n N inside hn chart recorded padding
  refine ⟨F,held,fun e he past future E entered β hβ => ?_⟩
  obtain ⟨root,P,X,Y,source,target,short⟩ := returns e he
  exact F.onFrameSupport.framed_mask_chord_thermal_of_dated_return inside hn hβ E e entered root P X Y
    source target K short past future

/-- One integer translation records the whole tube with a
prescribed return-length buffer. Additional chart vertices can
share that translation. -/
theorem native_rail_tube_placement (a : Axis) (r K : ℕ) (c : Cover) (w v : List Axis)
    (extra : Finset Cover) :
    ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), limit ≤ N → N < n.val →
      (∀ d : Axis, 0 ≤ (t+c) d ∧ (t+c) d+ab w d < n.val) ∧
      (0 < (t+c) a ∧ (t+c) a+ab w a ≤ N) ∧
      (∀ l ∈ railTubeLinks a r c w v, ∀ d : Axis,
        0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val) ∧
      (∀ e ∈ nativeRailAddresses a n N t (railTubeLinks a r c w v),
        K+2 ≤ e.1.val ∧ e.1.val+K < N) ∧
      (∀ x ∈ extra, ∀ d : Axis,
        ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) := by
  classical
  let T := railTubeLinks a r c w v
  let V := T.image Prod.fst ∪ ({c,c+ab w} : Finset Cover) ∪ extra
  let size := V.sup (fun x => (Finset.univ : Finset Axis).sup (fun d => (x d).natAbs))
  let t : Cover := fun _ => ((size+K+3:ℕ):ℤ)
  let limit := 2*size+2*K+4
  refine ⟨t,limit,fun n N large inside => ?_⟩
  have chart (x : Cover) (hx : x ∈ V) (d : Axis) :
      ((K+3:ℕ):ℤ) ≤ (t+x) d ∧ (t+x) d ≤ ((2*size+K+3:ℕ):ℤ) := by
    have bound : (x d).natAbs ≤ size := (Finset.le_sup (f := fun j : Axis => (x j).natAbs)
      (Finset.mem_univ d)).trans (Finset.le_sup
        (f := fun x : Cover => (Finset.univ : Finset Axis).sup (fun j => (x j).natAbs)) hx)
    have absBound : |x d| ≤ (size:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast bound
    obtain ⟨lo,hi⟩ := abs_le.mp absBound
    change _ ≤ ((size+K+3:ℕ):ℤ)+x d ∧ ((size+K+3:ℕ):ℤ)+x d ≤ _
    omega
  have c0 : c ∈ V := Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  have c1 : c+ab w ∈ V := Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  have endEq (d : Axis) : (t+(c+ab w)) d = (t+c) d+ab w d := by
    rw [← add_assoc]
    rfl
  have chartT (l : Edge Cover) (hl : l ∈ T) (d : Axis) :
      ((K+3:ℕ):ℤ) ≤ (t+l.1) d ∧ (t+l.1) d ≤ ((2*size+K+3:ℕ):ℤ) :=
    chart l.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))) d
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d
    have lo := (chart c c0 d).1
    have hi := (chart (c+ab w) c1 d).2
    rw [endEq] at hi
    dsimp [limit] at large
    omega
  · have lo := (chart c c0 a).1
    have hi := (chart (c+ab w) c1 a).2
    rw [endEq] at hi
    dsimp [limit] at large
    omega
  · intro l hl d
    have pack := chartT l hl d
    dsimp [limit] at large
    omega
  · intro e he
    obtain ⟨l,hl,time,_,_⟩ := mem_native_rail_addresses a n N t he
    have pack := chartT l hl a
    dsimp [limit] at large
    have atTime := projected_coordinate_val n (t+l.1) a (by omega) (by omega)
    omega
  · intro x hx d
    have pack := chart x (Finset.mem_union_right _ hx) d
    dsimp [limit] at large
    exact projected_coordinate_val n _ _ (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- The literal refined rail pays every complete incident staple
in one frame. The placement includes the two extra arc steps and
can include arbitrary prescribed chart vertices. -/
theorem pisot_rail_tube_uniform_staple_charge (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Axis → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) :
    ∃ K depth : ℕ, ∀ m ≥ depth, ∀ (u v : List Axis) (c : Cover) (extra : Finset Cover),
      let w := u.flatMap (sigma.iter m)
      ∃ (t : Cover) (lim : ℕ), ∀ (n : Side) (N : ℕ), lim ≤ N → N < n.val →
        let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
        (∀ x ∈ extra, ∀ d : Axis, ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        ∃ F : HeldShellForest R,
          nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ F.frameSupport ∧
          ∀ e ∈ R, (K+4 ≤ e.1.val ∧ e.1.val+(K+2) < N) ∧
            F.onFrameSupport.rootVertex e.2.1 = F.onFrameSupport.rootVertex (forward a e.2.1 e.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              β*(∫ z,F.onFrameSupport.nativeStapleClosingBill e.1.val e.2 z ∂wilsonStationaryPairPathLaw β N) ≤
                1152*((K+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a := by
  obtain ⟨K,depth,dated⟩ := pisot_rail_tube_uniform_dated_returns sigma pisot irr lengths a r
  refine ⟨K,depth,fun m hm u v c extra => ?_⟩
  intro w
  obtain ⟨t,lim,placement⟩ := native_rail_tube_placement a r (K+2) c w v extra
  refine ⟨t,max lim 3,fun n N large inside => ?_⟩
  intro R
  have hn : 2 ≤ n.val := by omega
  obtain ⟨chart,clock,padding,buffer,extraPlaced⟩ := placement n N ((le_max_left _ _).trans large) inside
  obtain ⟨F,held,returns⟩ := dated m hm u v t c n N inside hn chart clock padding
  refine ⟨extraPlaced,F,held,fun e he => ?_⟩
  obtain ⟨same,P,X,Y,source,target,short⟩ := returns e he
  obtain ⟨past,future⟩ := buffer e he
  have past' : K+4 ≤ e.1.val := by omega
  exact ⟨⟨past',future⟩,same,fun hβ =>
    F.onFrameSupport.native_staple_closing_bill_thermal_of_dated_return inside hn hβ
      e same P X Y source target K short past' future⟩


open PisotSpec.OrderedResidueSupport in
private theorem rail_box_in_full_tube (a : Axis) (r : ℕ) (c : Cover) (w : List Axis)
    (i : Fin w.length) :
    railBoxLinks a (r+1) (railOccurrenceEdge c w i).1 ⊆
      railTubeLinks a r c w (w.map fun d => d+1) := by
  classical
  have moved : ∀ d : Axis, d ≠ d+1 := by decide
  have ne : exchangeOccurrence c w i ≠ exchangeOccurrence c (w.map fun d => d+1) i := by
    intro h
    have iw : i.val < (w.map fun (d : Axis) => d+1).length := by simp [i.isLt]
    have edge := congrArg Prod.fst h
    dsimp only [exchangeOccurrence] at edge
    rw [List.getD_eq_getElem w 0 i.isLt,List.getD_eq_getElem (w.map fun d => d+1) 0 iw,List.getElem_map] at edge
    exact moved w[i] edge
  intro e he
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,he⟩)

open PisotSpec.OrderedResidueSupport in
/-- A retained spatial rail address has a copy one tick later in
the same padded tube. Its spatial endpoints are the original ones.
The extra address is a native draw, separate from the held occurrence. -/
theorem native_reference_link_has_next_tick_in_full_tube
    (a : Axis) (n : Side) (N r : ℕ) (t c : Cover) (w : List Axis)
    (padding : ∀ l ∈ railTubeLinks a r c w (w.map fun d => d+1), ∀ d : Axis,
      0 ≤ (t+l.1) d ∧ (t+l.1) d+1 < n.val)
    (x : PinnedLink N a n) (hx : x ∈ nativeRailAddresses a n N t (railReferenceLinks a c w))
    (room : x.1.val+1 < N+1) :
    ∃ y ∈ nativeRailAddresses a n N t (railTubeLinks a r c w (w.map fun d => d+1)),
      y.1.val = x.1.val+1 ∧ y.2 = x.2 := by
  classical
  obtain ⟨l,lRef,clock,row,axis⟩ := mem_native_rail_addresses a n N t hx
  obtain ⟨ref,space⟩ := Finset.mem_filter.mp lRef
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ref
  let l' : Edge Cover := (l.1+step a,l.2)
  let tube := railTubeLinks a r c w (w.map fun d => d+1)
  have ht : l ∈ tube := Finset.mem_union_left _ lRef
  have ht' : l' ∈ tube := by
    apply rail_box_in_full_tube a r c w i
    rw [eq]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,space,?_⟩
    · apply (mem_rail_box_vertices _ _ _).mpr
      intro d
      change |l.1 d+step a d-l.1 d| ≤ ((r+1:ℕ):ℤ)
      by_cases h : d = a <;> simp [step_apply,h] <;> omega
    · apply (mem_rail_box_vertices _ _ _).mpr
      intro d
      change |l.1 d+step a d+step l.2 d-l.1 d| ≤ ((r+1:ℕ):ℤ)
      have coord (e : Axis) : (step e : Cover) d = if d = e then 1 else 0 := by
        simp [step_apply]
      rw [coord a,coord l.2]
      by_cases h : d = a
      · simp [h,Ne.symm space] <;> omega
      · by_cases h' : d = l.2 <;> simp [h,h',space] <;> omega
  let p : Edge (Site n) := (exchangeTorusSite n (t+l'.1),l'.2)
  have addClock : (t+l'.1) a = (t+l.1) a+1 := by
    change t a+(l.1 a+step a a) = t a+l.1 a+1
    simp [step_apply,add_assoc]
  have clock' : (p.1 a).val = x.1.val+1 := by
    have pre := (padding l ht a)
    have post := (padding l' ht' a)
    have old := projected_coordinate_val n (t+l.1) a pre.1 (by omega)
    have new := projected_coordinate_val n (t+l'.1) a post.1 (by omega)
    change ((p.1 a).val:ℤ) = (t+l'.1) a at new
    omega
  have safe : (p.1 a).val < N+1 := by rw [clock']; exact room
  have spatial : p.2 ≠ a := space
  let y := wilsonFineHistoryAddress p spatial safe
  have belongs : y ∈ nativeRailAddresses a n N t tube := by
    refine Finset.mem_biUnion.mpr ⟨l',ht',?_⟩
    change y ∈ (if hs : p.2 ≠ a then if ht : (p.1 a).val < N+1 then {wilsonFineHistoryAddress p hs ht}
      else ∅ else ∅)
    simp only [dif_pos spatial,dif_pos safe,y,Finset.mem_singleton]
  refine ⟨y,belongs,clock',?_⟩
  apply Prod.ext
  · rw [row]
    funext d
    change ((t+l'.1) d.val:Per n) = ((t+l.1) d.val:Per n)
    have e : (t+l'.1) d.val = (t+l.1) d.val := by
      dsimp [l']
      simp [step_apply,d.property]
    rw [e]
  · exact Subtype.ext axis.symm

theorem HeldShellForest.frameSupport_unique_time {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    {v w : PinnedLink N a n} (hv : v ∈ F.frameSupport) (hw : w ∈ F.frameSupport)
    (same : v.2 = w.2) : v = w := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  have dx := (Finset.mem_filter.mp hx).2
  have dy := (Finset.mem_filter.mp hy).2
  change (F.link x).2 = (F.link y).2 at same
  have xEnd := F.endpoints x dx
  have yEnd := F.endpoints y dy
  dsimp only at xEnd yEnd
  rw [← same] at yEnd
  have xy : x = y := by
    cases h₁ : F.forwardRead x <;> cases h₂ : F.forwardRead y <;>
      simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at xEnd yEnd
    · exact xEnd.2.trans yEnd.2.symm
    · have xp : F.parent x = y := xEnd.1.trans yEnd.2.symm
      have yp : F.parent y = x := yEnd.1.trans xEnd.2.symm
      have a := F.parent_lt x dx
      have b := F.parent_lt y dy
      rw [xp] at a
      rw [yp] at b
      exact (Nat.lt_asymm a b).elim
    · have xp : F.parent x = y := xEnd.1.trans yEnd.2.symm
      have yp : F.parent y = x := yEnd.1.trans xEnd.2.symm
      have a := F.parent_lt x dx
      have b := F.parent_lt y dy
      rw [xp] at a
      rw [yp] at b
      exact (Nat.lt_asymm a b).elim
    · exact xEnd.2.trans yEnd.2.symm
  rw [xy]

set_option maxHeartbeats 1100000 in
/-- Retain every matched reference record and use the next draw at
the same spatial address as its free witness. The distinct native
copies have uniformly paid staples in the original placed forest. -/
theorem pisot_refined_reference_rail_supplies_free_witnesses
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) :
    ∃ (δ Q : ℝ) (depth : ℕ), 0 < δ ∧ 0 ≤ Q ∧ ∀ m ≥ depth,
      ∀ (u : List Axis), u ≠ [] → ∀ (c : Cover) (extra : Finset Cover),
      let w := u.flatMap (sigma.iter m)
      let v := w.map (fun d => d+1)
      ∃ (t : Cover) (lim : ℕ), ∀ (n : Side) (N : ℕ), lim ≤ N → N < n.val →
        let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
        let Ref := nativeRailAddresses a n N t (railReferenceLinks a c w)
        (∀ x ∈ extra, ∀ d : Axis, ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        ∃ (F : HeldShellForest R) (P : Finset (PinnedLink N a n)),
          Ref ⊆ F.frameSupport ∧ P ⊆ R \ F.frameSupport ∧ Ref.card ≤ P.card ∧ δ*lambda^m < (P.card:ℝ) ∧
          (∀ x ∈ Ref, ∃ y ∈ P, y.1.val = x.1.val+1 ∧ y.2 = x.2) ∧
          ∀ y ∈ P, (0 < y.1.val ∧ y.1.val < N) ∧
            F.onFrameSupport.rootVertex y.2.1 = F.onFrameSupport.rootVertex (forward a y.2.1 y.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β → β*(∫ z,F.onFrameSupport.nativeStapleClosingBill y.1.val y.2 z
              ∂wilsonStationaryPairPathLaw β N) ≤ Q := by
  classical
  obtain ⟨K,depth,dated⟩ := pisot_rail_tube_uniform_dated_returns sigma pisot irr lengths a r
  let d : Axis := a+1
  have spatial : d ≠ a := (show ∀ x : Axis, x+1 ≠ x by decide) a
  obtain ⟨δ,δ0,level,growth⟩ := pisot_refined_direction_count_lower sigma pisot irr lengths d
  let Q := 1152*((K+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine ⟨δ,Q,max depth level,δ0,by unfold Q; positivity,fun m hm u nonempty c extra => ?_⟩
  intro w v
  obtain ⟨t,lim,placement⟩ := native_rail_tube_placement a r (K+2) c w v extra
  refine ⟨t,max lim 2,fun n N large inside => ?_⟩
  intro R Ref
  have hn : 2 ≤ n.val := by omega
  obtain ⟨chart,clock,padding,buffer,placed⟩ := placement n N ((le_max_left _ _).trans large) inside
  obtain ⟨F,held,returns⟩ := dated m ((le_max_left _ _).trans hm) u v t c n N inside hn chart clock padding
  have refSub : Ref ⊆ R := native_rail_addresses_mono a n N t Finset.subset_union_left
  have copies (x : Ref) : ∃ y ∈ R, y.1.val = x.1.1.val+1 ∧ y.2 = x.1.2 := by
    have room := (buffer x.1 (refSub x.2)).2
    exact native_reference_link_has_next_tick_in_full_tube a n N r t c w padding x.1 x.2 (by omega)
  choose f image clockEq sameAddr using copies
  let P := (Finset.univ : Finset Ref).image f
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    have time := congrArg (fun z : PinnedLink N a n => z.1.val) eq
    rw [clockEq x,clockEq y] at time
    exact Prod.ext (Fin.ext (Nat.succ.inj time))
      ((sameAddr x).symm.trans ((congrArg Prod.snd eq).trans (sameAddr y)))
  have noHold (x : Ref) : f x ∉ F.frameSupport := by
    intro hx
    have eq := F.frameSupport_unique_time hx (held x.2) (sameAddr x)
    have h := clockEq x
    rw [eq] at h
    omega
  have size : P.card = Ref.card := by
    unfold P
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
  have dense : δ*lambda^m < (P.card:ℝ) := by
    have count : δ*lambda^m < (w.count d:ℝ) := by
      obtain ⟨first,rest,shape⟩ := List.exists_cons_of_ne_nil nonempty
      have cover : (sigma.iter m first).count d ≤ w.count d := by
        unfold w
        rw [shape,List.flatMap_cons,List.count_append]
        exact Nat.le_add_right _ _
      exact (growth m ((le_max_right _ _).trans hm) first).trans_le (by exact_mod_cast cover)
    have leg : w.count d ≤ (w.filter fun e => e != a).length := by
      rw [← List.count_filter (l := w) (p := fun e => e != a) (a := d) (by simpa using spatial)]
      exact List.count_le_length
    rw [size]
    change δ*lambda^m < ((nativeRailAddresses a n N t (railReferenceLinks a c w)).card:ℝ)
    rw [native_reference_rail_card a n N t c w chart clock]
    exact count.trans_le (by exact_mod_cast leg)
  refine ⟨placed,F,P,held,?_,size.ge,dense,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr ⟨image x,noHold x⟩
  · intro x hx
    let k : Ref := ⟨x,hx⟩
    exact ⟨f k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,clockEq k,sameAddr k⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨early,late⟩ := buffer (f x) (image x)
    obtain ⟨root,P₀,X,Y,src,tgt,short⟩ := returns (f x) (image x)
    refine ⟨⟨by omega,by omega⟩,root,fun hβ => ?_⟩
    exact F.onFrameSupport.native_staple_closing_bill_thermal_of_dated_return inside hn hβ
      (f x) root P₀ X Y src tgt K short (by omega) late

private theorem rail_reference_links_append (a : Axis) (c : Cover) (u v : List Axis) :
    railReferenceLinks a c (u++v) =
      railReferenceLinks a c u ∪ railReferenceLinks a (c+ab u) v := by
  induction u generalizing c with
  | nil => simp [railReferenceLinks,ab_nil]
  | cons d u ih =>
    have step_eq : (step d : Cover) = Pi.single d 1 := by
      funext j
      simp [Pi.single_apply]
    simp only [List.cons_append,rail_reference_links_cons,ih,ab_cons,← step_eq,add_assoc,
      Finset.union_assoc]

private theorem rail_reference_link_clock_bounds (a : Axis) (c : Cover) (w : List Axis)
    {e : Edge Cover} (he : e ∈ railReferenceLinks a c w) :
    c a ≤ e.1 a ∧ e.1 a ≤ c a+ab w a := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
  have h : (w.take i.val).count a ≤ w.count a :=
    List.Sublist.count_le a (List.take_sublist i.val w)
  change c a ≤ c a+((w.take i.val).count a:ℤ) ∧
    c a+((w.take i.val).count a:ℤ) ≤ c a+(w.count a:ℤ)
  omega

/-- Count literal clock positions using half-open refined blocks. A
selected link strictly before the block's last clock cannot be reused
as a witness from any later block. -/
private theorem rail_clock_count_of_blocks (a : Axis) (u : List Axis) (c : Cover)
    (F : Axis → List Axis)
    (pick : ∀ b c, ∃ e ∈ railReferenceLinks a c (F b), e.1 a < c a+ab (F b) a) :
    u.length ≤ ((railReferenceLinks a c (u.flatMap F)).image (fun e => e.1 a)).card := by
  classical
  induction u generalizing c with
  | nil => simp
  | cons b u ih =>
    obtain ⟨e,he,early⟩ := pick b c
    let A := (railReferenceLinks a c (F b)).image (fun e => e.1 a)
    let B := (railReferenceLinks a (c+ab (F b)) (u.flatMap F)).image (fun e => e.1 a)
    have outside : e.1 a ∉ B := by
      intro h
      obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp h
      exact (not_lt_of_ge ((rail_reference_link_clock_bounds a _ _ hf).1.trans_eq eq)) early
    have inside : insert (e.1 a) B ⊆ A ∪ B := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
      · exact Finset.mem_union_right _ h
    rw [List.flatMap_cons,rail_reference_links_append,Finset.image_union,List.length_cons]
    have count := Finset.card_le_card inside
    rw [Finset.card_insert_of_notMem outside] at count
    exact (Nat.succ_le_succ (ih (c+ab (F b)))).trans count

set_option maxHeartbeats 1000000 in
private theorem pisot_refined_reference_rail_clock_growth (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Axis → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) :
    ∃ (δ : ℝ) (depth : ℕ), 0 < δ ∧ ∀ m ≥ depth, ∀ u : List Axis, u ≠ [] → ∀ c : Cover,
      δ*lambda^m <
        (((railReferenceLinks a c (u.flatMap (sigma.iter m))).image (fun e => e.1 a)).card:ℝ) := by
  classical
  let d : Axis := a+1
  have da : d ≠ a := (show ∀ x : Axis, x+1 ≠ x by decide) a
  have lambda0 := zero_lt_one.trans pisot.2.1
  obtain ⟨ε,ε0,k,grow⟩ := pisot_refined_direction_count_lower sigma pisot irr lengths a
  obtain ⟨ε',ε'0,k',grow'⟩ := pisot_refined_direction_count_lower sigma pisot irr lengths d
  let q := max k k'
  let p := q+q
  have hasA (b : Axis) : a ∈ sigma.iter q b := by
    apply List.count_pos_iff.mp
    have h := (mul_pos ε0 (pow_pos lambda0 q)).trans (grow q (le_max_left _ _) b)
    exact_mod_cast h
  have hasD (b : Axis) : d ∈ sigma.iter q b := by
    apply List.count_pos_iff.mp
    have h := (mul_pos ε'0 (pow_pos lambda0 q)).trans (grow' q (le_max_right _ _) b)
    exact_mod_cast h
  have pick (b : Axis) (c : Cover) :
      ∃ e ∈ railReferenceLinks a c (sigma.iter p b), e.1 a < c a+ab (sigma.iter p b) a := by
    obtain ⟨b₁,rest,split⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hasA b))
    have more : rest ≠ [] := by
      intro nil
      have ha := hasA b
      have hd := hasD b
      rw [split,nil] at ha hd
      exact da ((List.mem_singleton.mp hd).trans (List.mem_singleton.mp ha).symm)
    obtain ⟨b₂,_,shape⟩ := List.exists_cons_of_ne_nil more
    have second : a ∈ rest.flatMap (sigma.iter q) := by
      rw [shape,List.flatMap_cons]
      exact List.mem_append_left _ (hasA b₂)
    have positive : 0 < ab (rest.flatMap (sigma.iter q)) a := by
      change 0 < (((rest.flatMap (sigma.iter q)).count a):ℤ)
      exact_mod_cast (List.count_pos_iff.mpr second)
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp (hasD b₁)
    let j : Fin (sigma.iter q b₁).length := ⟨i,hi⟩
    let e := railOccurrenceEdge c (sigma.iter q b₁) i
    have ref : e ∈ railReferenceLinks a c (sigma.iter q b₁) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem
        (fun j : Fin (sigma.iter q b₁).length => railOccurrenceEdge c (sigma.iter q b₁) j)
        (Finset.mem_univ j),?_⟩
      simpa only [e,railOccurrenceEdge,exchangeOccurrence,List.getD_eq_getElem _ _ hi,h] using da
    have bound := (rail_reference_link_clock_bounds a c _ ref).2
    rw [show sigma.iter p b = sigma.iter q b₁ ++ rest.flatMap (sigma.iter q) by
      change sigma.iter (q+q) b = _
      rw [sigma.iter_add,split,List.flatMap_cons]]
    rw [rail_reference_links_append,ab_append]
    refine ⟨e,Finset.mem_union_left _ ref,?_⟩
    change e.1 a < c a+(ab (sigma.iter q b₁) a+ab (rest.flatMap (sigma.iter q)) a)
    omega
  let δ := ε/lambda^p
  refine ⟨δ,k+p,div_pos ε0 (pow_pos lambda0 p),fun m hm u nonempty c => ?_⟩
  let j := m-p
  have jp : j+p = m := Nat.sub_add_cancel (by omega)
  let coarse := u.flatMap (sigma.iter j)
  have split : u.flatMap (sigma.iter m) = coarse.flatMap (sigma.iter p) := by
    unfold coarse
    rw [List.flatMap_assoc]
    apply congrArg (fun F : Axis → List Axis => u.flatMap F)
    funext b
    exact (congrArg (fun depth => sigma.iter depth b) jp.symm).trans (sigma.iter_add j p b)
  have count := rail_clock_count_of_blocks a coarse c (sigma.iter p) pick
  obtain ⟨b,rest,shape⟩ := List.exists_cons_of_ne_nil nonempty
  have size : (sigma.iter j b).count a ≤ coarse.length := by
    unfold coarse
    rw [shape,List.flatMap_cons,List.length_append]
    exact List.count_le_length.trans (Nat.le_add_right _ _)
  have scale : δ*lambda^m = ε*lambda^j := by
    rw [← jp,pow_add]
    dsimp only [δ]
    field_simp
  rw [split,scale]
  exact (grow j (by omega) b).trans_le (by exact_mod_cast size.trans count)

/-- The witness one tick after a held reference link closes through
the original parent edge. Its dated return has bounded length even
if the common recorded prefix extends through the whole rail. -/
private theorem HeldShellForest.next_tick_reference_return {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) {x y : PinnedLink N a n} (held : x ∈ F.frameSupport)
    (time : y.1.val = x.1.val+1) (same : y.2 = x.2) :
    F.rootVertex y.2.1 = F.rootVertex (forward a y.2.1 y.2.2) ∧
      ∃ P X Y : List (ℕ × Step),
        F.datedSpatialPath y.2.1 = P++X ∧
        F.datedSpatialPath (forward a y.2.1 y.2.2) = P++Y ∧
        (datedLinkReturn y X Y).length ≤ 5 := by
  classical
  obtain ⟨v,hv,pin⟩ := Finset.mem_image.mp held
  have hv' := (Finset.mem_filter.mp hv).2
  have addr : (F.link v).2 = y.2 := (congrArg Prod.snd pin).trans same.symm
  have tick : (F.link v).1.val+1 = x.1.val := by
    simpa only [Fin.val_succ] using congrArg (fun z : PinnedLink N a n => z.1.val) pin
  let s := (x.1.val, if F.forwardRead v then posDir y.2.2.val else negDir y.2.2.val)
  have root : F.rootVertex v = F.rootVertex (F.parent v) := by
    rw [HeldShellForest.rootVertex,dif_neg hv']
  have paths : F.datedSpatialPath v = F.datedSpatialPath (F.parent v) ++ [s] := by
    rw [HeldShellForest.datedSpatialPath.eq_1,dif_neg hv',tick,addr]
  have length (X Y : List (ℕ × Step)) (len : X.length+Y.length = 1)
      (first : ∀ q ∈ X, q = s) (second : ∀ q ∈ Y, q = s) :
      (datedLinkReturn y X Y).length ≤ 5 := by
    have within (q : ℕ × Step) (h : q = s) : x.1.val ≤ q.1 ∧ q.1 ≤ y.1.val := by
      subst q
      change x.1.val ≤ x.1.val ∧ x.1.val ≤ y.1.val
      omega
    have h := dated_link_return_length_le y X Y (lo := x.1.val) (hi := y.1.val)
      (by omega) le_rfl (fun q hq => within q (first q hq)) (fun q hq => within q (second q hq))
    rw [len,show y.1.val-x.1.val = 1 by omega] at h
    exact h
  have e := F.endpoints v hv'
  rw [addr] at e
  cases h : F.forwardRead v
  · simp only [h,Bool.false_eq_true,if_false] at e
    rw [← e.1,← e.2]
    refine ⟨root,F.datedSpatialPath (F.parent v),[s],[],paths,by simp,?_⟩
    exact length _ _ (by simp) (fun q hq => List.mem_singleton.mp hq) (by simp)
  · simp only [h,if_true] at e
    rw [← e.2,← e.1]
    refine ⟨root.symm,F.datedSpatialPath (F.parent v),[],[s],by simp,paths,?_⟩
    exact length _ _ (by simp) (by simp) (fun q hq => List.mem_singleton.mp hq)

set_option maxHeartbeats 1500000 in
/-- The original pair of refined words supplies free witnesses at
Perron many different clock dates. The held forest stays on its
original tube. Each witness closes around its held reference link
one tick earlier, with the complete native staple charged there. -/
theorem pisot_refined_rail_supplies_distinct_clock_witnesses
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) :
    ∃ (δ Q : ℝ) (depth : ℕ), 0 < δ ∧ 0 ≤ Q ∧ ∀ m ≥ depth,
      ∀ (u v : List Axis), u ≠ [] → ∀ (c : Cover) (extra : Finset Cover),
      let w := u.flatMap (sigma.iter m)
      let w' := v.flatMap (sigma.iter m)
      ∃ (t : Cover) (lim : ℕ), ∀ (n : Side) (N : ℕ), lim ≤ N → N < n.val →
        let R := nativeRailAddresses a n N t (railTubeLinks a r c w w')
        let Ref := nativeRailAddresses a n N t (railReferenceLinks a c w)
        (∀ x ∈ extra, ∀ d : Axis, ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        ∃ (F : HeldShellForest R) (P : Finset (PinnedLink N a n)),
          Ref ⊆ F.frameSupport ∧ Disjoint P F.frameSupport ∧
          δ*lambda^m < ((P.image (fun y => y.1.val)).card:ℝ) ∧
          (∀ x ∈ Ref, ∃ y ∈ P, y.1.val = x.1.val+1 ∧ y.2 = x.2) ∧
          ∀ y ∈ P, (0 < y.1.val ∧ y.1.val < N) ∧
            F.onFrameSupport.rootVertex y.2.1 = F.onFrameSupport.rootVertex (forward a y.2.1 y.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β → β*(∫ z,F.onFrameSupport.nativeStapleClosingBill y.1.val y.2 z
              ∂wilsonStationaryPairPathLaw β N) ≤ Q := by
  classical
  obtain ⟨δ,depth,δ0,grow⟩ := pisot_refined_reference_rail_clock_growth sigma pisot irr lengths a
  let Q := 1152*((5+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a
  have Q0 : 0 ≤ Q := by
    unfold Q wilsonVacuumLocalThermalConstant
    positivity
  refine ⟨δ,Q,depth,δ0,Q0,fun m hm u v nonempty c extra => ?_⟩
  intro w w'
  obtain ⟨t,lim,place⟩ := native_rail_tube_placement a r 10 c w w' extra
  refine ⟨t,max lim 2,fun n N large inside => ?_⟩
  intro R Ref
  have hn : 2 ≤ n.val := by omega
  obtain ⟨chart,clock,padding,buffer,placed⟩ := place n N ((le_max_left _ _).trans large) inside
  obtain ⟨F,held,_⟩ := native_rail_tube_dated_returns a n N r hn t c w w' chart clock
    (fun e he d => padding e he d)
  have inTube : Ref ⊆ R := native_rail_addresses_mono a n N t Finset.subset_union_left
  let f (x : Ref) : PinnedLink N a n :=
    (⟨x.1.1.val+1,by have := (buffer x.1 (inTube x.2)).2; omega⟩,x.1.2)
  let P := (Finset.univ : Finset Ref).image f
  let dates := P.image (fun y => y.1.val)
  have chartDates :
      (railReferenceLinks a c w).image (fun e => e.1 a) ⊆
        dates.image (fun j : ℕ => (j:ℤ)-t a-1) := by
    intro date hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    let l : Edge (Site n) := (exchangeTorusSite n (t+e.1),e.2)
    have space : l.2 ≠ a := (Finset.mem_filter.mp he).2
    have pad := padding e (Finset.mem_union_left _ he) a
    have coordinate : ((l.1 a).val:ℤ) = (t+e.1) a :=
      projected_coordinate_val n (t+e.1) a pad.1 ((lt_add_one _).trans pad.2)
    have bound := (rail_reference_link_clock_bounds a c w he).2
    have room : (l.1 a).val < N+1 := by
      change ((l.1 a).val:ℤ) = t a+e.1 a at coordinate
      have latest : t a+c a+ab w a ≤ N := clock.2
      omega
    let x := wilsonFineHistoryAddress l space room
    have xRef : x ∈ Ref := by
      apply Finset.mem_biUnion.mpr
      refine ⟨e,he,?_⟩
      change x ∈ (if hs : l.2 ≠ a then if ht : (l.1 a).val < N+1 then
        {wilsonFineHistoryAddress l hs ht} else ∅ else ∅)
      rw [dif_pos space,dif_pos room]
      exact Finset.mem_singleton_self _
    let y := f ⟨x,xRef⟩
    have nativeDate : y.1.val ∈ dates :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f (Finset.mem_univ _))
    refine Finset.mem_image.mpr ⟨y.1.val,nativeDate,?_⟩
    change ((((l.1 a).val+1:ℕ):ℤ)-t a-1) = e.1 a
    rw [Nat.cast_add,Nat.cast_one,coordinate]
    change (t a+e.1 a)+1-t a-1 = e.1 a
    omega
  have count := (Finset.card_le_card chartDates).trans Finset.card_image_le
  have dense : δ*lambda^m < (dates.card:ℝ) :=
    (grow m hm u nonempty c).trans_le (by exact_mod_cast count)
  refine ⟨placed,F,P,held,?_,dense,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro y hy hF
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    have eq := congrArg (fun z : PinnedLink N a n => z.1.val)
      (F.frameSupport_unique_time hF (held x.2) (show (f x).2 = x.1.2 from rfl))
    change x.1.1.val+1 = x.1.1.val at eq
    omega
  · intro x hx
    exact ⟨f ⟨x,hx⟩,Finset.mem_image_of_mem f (Finset.mem_univ _),rfl,rfl⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨early,late⟩ := buffer x.1 (inTube x.2)
    obtain ⟨roots,P₀,X,Y,source,target,short⟩ :=
      F.next_tick_reference_return (y := f x) (held x.2) rfl rfl
    have hr : F.onFrameSupport.rootVertex (f x).2.1 =
        F.onFrameSupport.rootVertex (forward a (f x).2.1 (f x).2.2) := by
      simpa only [F.on_frame_support_root] using roots
    refine ⟨⟨by change 0 < x.1.1.val+1; omega,by change x.1.1.val+1 < N; omega⟩,hr,fun hβ => ?_⟩
    exact F.onFrameSupport.native_staple_closing_bill_thermal_of_dated_return inside hn hβ
      (f x) hr P₀ X Y ((F.on_frame_support_dated_path _).trans source)
      ((F.on_frame_support_dated_path _).trans target) 5 short (by change 9 ≤ x.1.1.val+1; omega)
      (by change x.1.1.val+1+7 < N; omega)

set_option maxHeartbeats 1500000 in
open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- Place the forest and its chart with an arbitrary time margin
chosen at the fine level. The unwrapped addresses and thermal
estimates use that same translation. -/
theorem pisot_refined_chart_sparse_action_buffered_with_survivor
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∃ Qc C : ℝ, 0 ≤ Qc ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth, ∀ margin : ℕ,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        (∀ x ∈ coverChartVertices (pisotRefinedCoverEdges sigma m E), ∀ d : Axis,
          ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          (∀ x ∈ Chart, margin < x.1.val ∧ x.1.val+margin < N) ∧
          (∀ x ∈ Chart, F.onFrameSupport.rootVertex x.2.1 =
              F.onFrameSupport.rootVertex (forward a x.2.1 x.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              β*(∫ z,F.onFrameSupport.nativeStapleClosingBill x.1.val x.2 z
                ∂wilsonStationaryPairPathLaw β N) ≤ Qc) ∧
          (∀ R : Finset (PinnedLink N a n), R ⊆ Chart → ∀ {β : ℝ}, 1 ≤ β →
            (∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame R z|
              ∂wilsonStationaryPairPathLaw β N) ≤ (R.card:ℝ)*C) ∧
          ∀ (R G : ℕ → Finset (PinnedLink N a n)) (M : ℕ),
            (∀ k < M, G k ⊆ Chart) → (∀ k < M, Disjoint (G k) F.frameSupport) →
            (∀ j < M, ∀ k < M, j ≠ k → Disjoint (G j) (G k)) →
            (∀ k < M, ∀ e : Tile a n, (Fin.last N,e) ∉ R k) →
            ∀ {β : ℝ}, 1 ≤ β →
            ∀ W : ℕ → PairedHistory N a n → ℝ, (∀ k < M, BM (W k)) →
              (∀ k z, 0 ≤ W k z) → (∀ k z, W k z ≤ 1) →
            let q (z : PairedHistory N a n) := repaintPairedHistory
              (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm z).1)⁻¹ z
            (∑ k ∈ Finset.range M,∫ z,W k z*|heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (R k) z|
              ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m +
                ∑ k ∈ Finset.range M, ∫ z,W k z*|∑ i ∈ pinnedCutInteractionsOffMatches (F.frameSupport ∪ G k) (R k),
                  pinnedInteractionLogCharge β (q z).1 (q z).2 (R k) i| ∂wilsonStationaryPairPathLaw β N := by
  classical
  obtain ⟨o,u,r,roster⟩ := pisot_refined_chart_sparse_off_reference sigma pisot irreducible lengths E
  obtain ⟨K,k,thermal⟩ := pisot_rail_tube_uniform_dated_returns sigma pisot irreducible lengths a r
  let Q := 32*(K:ℝ)^4*wilsonVacuumLocalThermalConstant a
  let Qc := 1152*((K+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a
  let C := (pinnedIncidentCapacity a : ℝ)*(32*Q+8*wilsonVacuumLocalThermalConstant a)
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have Q0 : 0 ≤ Q := by dsimp [Q]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Qc,C,(by unfold Qc; positivity),C0,?_⟩
  intro ε ε0
  let δ := ε/(C+1)
  have δ0 : 0 < δ := div_pos ε0 (by positivity)
  obtain ⟨depth,estimate⟩ := roster δ δ0
  refine ⟨max depth k,fun m hm margin => ?_⟩
  obtain ⟨sparse,near⟩ := estimate m ((le_max_left depth k).trans hm)
  let c := (sigma.mat^m).mulVec o
  let w := u.flatMap (sigma.iter m)
  let v := w.map (fun d : Axis => d+1)
  let P := Finset.univ.image (fun (i : Fin w.length) => railOccurrenceEdge c w i)
  let A := pisotRefinedCoverEdges sigma m E
  let Tube := railTubeLinks a r c w v
  have nearTube : A.filter (fun e => e.2 ≠ a) ⊆ Tube := by
    intro e he
    obtain ⟨inside,hspace⟩ := Finset.mem_filter.mp he
    obtain ⟨i,h⟩ := near e inside
    apply rail_box_in_full_tube a r c w i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,hspace,?_⟩
    · apply (mem_rail_box_vertices _ _ _).mpr
      intro d
      exact (h d).trans (by rw [Nat.cast_add,Nat.cast_one]; omega)
    · apply (mem_rail_box_vertices _ _ _).mpr
      intro d
      have leOne : |(step e.2 : Cover) d| ≤ 1 := by
        simp [step_apply]
        split <;> norm_num
      change |e.1 d+(step e.2 : Cover) d-(c+cut w i) d| ≤ ((r+1 : ℕ):ℤ)
      rw [show e.1 d+(step e.2 : Cover) d-(c+cut w i) d =
        (e.1 d-(c+cut w i) d)+(step e.2 : Cover) d by ring,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le ..).trans (add_le_add (h d) leOne)
  obtain ⟨t,limit,placed⟩ := native_rail_tube_placement a r (K+2+margin) c w v (coverChartVertices A)
  refine ⟨t,limit,fun n N hn big recorded => ?_⟩
  intro Chart
  let B := nativeRailAddresses a n N t Tube
  obtain ⟨frame,past,openTube,buffer,clock⟩ := placed n N big recorded
  obtain ⟨F,shared,returns⟩ := thermal m ((le_max_right depth k).trans hm) u v t c n N
    recorded hn frame past openTube
  have inTube : Chart ⊆ B := by
    apply (native_rail_addresses_mono a n N t nearTube).trans'
    intro e he
    obtain ⟨l,hl,addr⟩ := Finset.mem_biUnion.mp he
    refine Finset.mem_biUnion.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,?_⟩,addr⟩
    by_contra axial
    simp [axial] at addr
  have box (x) (hx : x ∈ Chart) : margin < x.1.val ∧ x.1.val+margin < N := by
    have hb := buffer x (inTube hx)
    omega
  have staple (x) (hx : x ∈ Chart) : F.onFrameSupport.rootVertex x.2.1 =
      F.onFrameSupport.rootVertex (forward a x.2.1 x.2.2) ∧ ∀ {β : ℝ}, 1 ≤ β →
      β*(∫ z,F.onFrameSupport.nativeStapleClosingBill x.1.val x.2 z
        ∂wilsonStationaryPairPathLaw β N) ≤ Qc := by
    have actual := inTube hx
    obtain ⟨root,P,X,Y,src,tgt,fine⟩ := returns x actual
    obtain ⟨past,future⟩ := buffer x actual
    exact ⟨root,fun hβ => F.onFrameSupport.native_staple_closing_bill_thermal_of_dated_return
      recorded hn hβ x root P X Y src tgt K fine (by omega) (by omega)⟩
  refine ⟨clock,B,F,box,staple,?_,?_⟩
  · intro R sub β hβ
    have buff (e : Tile a n) : (Fin.last N,e) ∉ R := by
      intro hit
      have b := (box _ (sub hit)).2
      simp only [Fin.val_last] at b
      omega
    have thermal (v : PinnedLink N a n) (hv : v ∈ R \ ∅) :
        β*(∫ z,(framedMaskChord F.frameSupport R F.onFrameSupport.frame v z)^2
          ∂wilsonStationaryPairPathLaw β N) ≤ Q := by
      have r := (Finset.mem_sdiff.mp hv).1
      have inB := inTube (sub r)
      obtain ⟨root,P,X,Y,src,tgt,short⟩ := returns v inB
      have bounds := buffer v inB
      exact F.onFrameSupport.framed_mask_chord_thermal_of_dated_return recorded hn hβ
        R v r root P X Y src tgt K short (by omega) (by omega)
    have budget := framed_mask_action_le_sparse_thermal hn hβ (by norm_num : (0:ℝ)<1)
      F.frameSupport R ∅ buff F.onFrameSupport.frame F.onFrameSupport.continuous_frame.measurable
      (by simp) Q Q0 thermal
    simpa only [heldFramedMaskAction,C,Finset.sdiff_empty,inv_one,
      show (16*(1+1):ℝ) = 32 by norm_num,one_mul,← mul_assoc, mul_assoc] using budget
  intro R G M sub dis apart bufferR β hβ W wb w0 w1 q
  let exterior (k : ℕ) := ∫ z,W k z*|∑ i ∈ pinnedCutInteractionsOffMatches (F.frameSupport ∪ G k) (R k),
    pinnedInteractionLogCharge β (q z).1 (q z).2 (R k) i| ∂wilsonStationaryPairPathLaw β N
  have missing (S : Finset (PinnedLink N a n)) (sub : S ⊆ Chart) (dis : Disjoint S F.frameSupport) :
      S ⊆ nativeRailAddresses a n N t (A \ P) := by
    intro e he
    obtain ⟨l,hl,addr⟩ := Finset.mem_biUnion.mp (sub he)
    refine Finset.mem_biUnion.mpr ⟨l,Finset.mem_sdiff.mpr ⟨hl,?_⟩,addr⟩
    intro hp
    have space : l.2 ≠ a := by
      intro axial
      simp [axial] at addr
    have ref : l ∈ railReferenceLinks a c w := Finset.mem_filter.mpr ⟨hp,space⟩
    exact Finset.disjoint_left.mp dis he (shared (Finset.mem_biUnion.mpr ⟨l,ref,addr⟩))
  have charge (k : ℕ) (hk : k ∈ Finset.range M) :
      (∫ z,W k z*|heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (R k) z|
        ∂wilsonStationaryPairPathLaw β N) ≤ ((G k).card:ℝ)*C+exterior k := by
    have hk' := Finset.mem_range.mp hk
    have fit := sub k hk'
    have price := framed_mask_action_le_chart_thermal_add_weighted_exterior hn hβ (ρ := 1) one_pos
      F.frameSupport (R k) (G k) (bufferR k hk') F.onFrameSupport.frame
      F.onFrameSupport.continuous_frame.measurable (fun z v hv => F.frameSupport_agrees z v hv)
      (W k) (wb k hk') (w0 k) (w1 k) Q0
      (fun e he => by
        have h := Finset.mem_sdiff.mp he
        have inB := inTube (fit h.1)
        obtain ⟨root,P,X,Y,src,tgt,fine⟩ := returns e inB
        obtain ⟨early,late⟩ := buffer e inB
        exact F.onFrameSupport.framed_mask_chord_thermal_of_dated_return recorded hn hβ
          (G k) e h.1 root P X Y src tgt K fine (by omega) (by omega))
    simpa only [heldFramedMaskAction,C,exterior,inv_one,← mul_assoc,
      show (16*(1+1):ℝ) = 32 by norm_num,one_mul,mul_one] using price
  let J := Finset.range M
  let combined := J.biUnion G
  have route : combined ⊆ Chart := by
    intro v h
    obtain ⟨k,hk,hR⟩ := Finset.mem_biUnion.mp h
    exact sub k (Finset.mem_range.mp hk) hR
  have held : Disjoint combined F.frameSupport := by
    apply Finset.disjoint_left.mpr
    intro v h hh
    obtain ⟨k,hk,hR⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (dis k (Finset.mem_range.mp hk)) hR hh
  have count : (combined.card:ℝ) ≤ δ*lambda^m :=
    (Nat.cast_le.mpr ((Finset.card_le_card (missing combined route held)).trans
      (native_rail_addresses_card_le a n N t _))).trans sparse
  have disjoint : (↑J : Set ℕ).PairwiseDisjoint G := by
    intro j hj k hk ne
    exact apart j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk) ne
  have equal : (∑ k ∈ J, ((G k).card:ℝ)) = (combined.card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion disjoint).symm
  have price' := Finset.sum_le_sum charge
  change _ ≤ ∑ k ∈ J, (((G k).card:ℝ)*C+exterior k) at price'
  rw [Finset.sum_add_distrib,← Finset.sum_mul,equal] at price'
  have coeff := div_mul_cancel₀ ε (show C+1 ≠ 0 by positivity)
  change δ*(C+1) = ε at coeff
  have e : δ*C ≤ ε := by nlinarith only [coeff,δ0]
  have chartCost := ((mul_le_mul_of_nonneg_right count C0).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right e (pow_nonneg (zero_lt_one.trans pisot.2.1).le _))
  exact price'.trans (add_le_add chartCost le_rfl)

set_option maxHeartbeats 1500000 in
open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The unweighted version of the buffered chart estimate. -/
theorem pisot_refined_chart_sparse_action_buffered
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∃ Qc C : ℝ, 0 ≤ Qc ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth, ∀ margin : ℕ,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        (∀ x ∈ coverChartVertices (pisotRefinedCoverEdges sigma m E), ∀ d : Axis,
          ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          (∀ x ∈ Chart, margin < x.1.val ∧ x.1.val+margin < N) ∧
          (∀ x ∈ Chart, F.onFrameSupport.rootVertex x.2.1 =
              F.onFrameSupport.rootVertex (forward a x.2.1 x.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              β*(∫ z,F.onFrameSupport.nativeStapleClosingBill x.1.val x.2 z
                ∂wilsonStationaryPairPathLaw β N) ≤ Qc) ∧
          (∀ R : Finset (PinnedLink N a n), R ⊆ Chart → ∀ {β : ℝ}, 1 ≤ β →
            (∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame R z|
              ∂wilsonStationaryPairPathLaw β N) ≤ (R.card:ℝ)*C) ∧
          ∀ (R G : ℕ → Finset (PinnedLink N a n)) (M : ℕ),
            (∀ k < M, G k ⊆ Chart) → (∀ k < M, Disjoint (G k) F.frameSupport) →
            (∀ j < M, ∀ k < M, j ≠ k → Disjoint (G j) (G k)) →
            (∀ k < M, ∀ e : Tile a n, (Fin.last N,e) ∉ R k) →
            ∀ {β : ℝ}, 1 ≤ β →
            let q (z : PairedHistory N a n) := repaintPairedHistory
              (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm z).1)⁻¹ z
            (∑ k ∈ Finset.range M,∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (R k) z|
              ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m +
                ∑ k ∈ Finset.range M, ∫ z, |∑ i ∈ pinnedCutInteractionsOffMatches (F.frameSupport ∪ G k) (R k),
                  pinnedInteractionLogCharge β (q z).1 (q z).2 (R k) i| ∂wilsonStationaryPairPathLaw β N := by
  obtain ⟨Qc,C,Qc0,C0,place⟩ :=
    pisot_refined_chart_sparse_action_buffered_with_survivor sigma pisot irreducible lengths a E
  refine ⟨Qc,C,Qc0,C0,fun ε ε0 => ?_⟩
  obtain ⟨depth,atScale⟩ := place ε ε0
  refine ⟨depth,fun m hm margin => ?_⟩
  obtain ⟨t,limit,native⟩ := atScale m hm margin
  refine ⟨t,limit,fun n N hn hN inside => ?_⟩
  obtain ⟨clock,B,F,buffer,staples,localBill,budget⟩ := native n N hn hN inside
  refine ⟨clock,B,F,buffer,staples,localBill,?_⟩
  intro R G M sub dis apart buf β β1
  simpa only [one_mul] using budget R G M sub dis apart buf β1
    (fun _ _ => 1) (fun _ _ => BM.const 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)

set_option maxHeartbeats 1500000 in
open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- Charge the full staple of a native witness and the action of
complete cuts in one placed forest. Disjoint chart marks have a
sub-Perron bill. The remaining term counts actual exterior straddlers. -/
theorem pisot_refined_chart_sparse_action_add_exterior_and_staples
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∃ Qc : ℝ, 0 ≤ Qc ∧ ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          (∀ x ∈ Chart, 0 < x.1.val ∧ x.1.val < N) ∧
          (∀ x ∈ Chart, F.onFrameSupport.rootVertex x.2.1 =
              F.onFrameSupport.rootVertex (forward a x.2.1 x.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              β*(∫ z,F.onFrameSupport.nativeStapleClosingBill x.1.val x.2 z
                ∂wilsonStationaryPairPathLaw β N) ≤ Qc) ∧
          ∀ (R G : ℕ → Finset (PinnedLink N a n)) (M : ℕ),
            (∀ k < M, G k ⊆ Chart) → (∀ k < M, Disjoint (G k) F.frameSupport) →
            (∀ j < M, ∀ k < M, j ≠ k → Disjoint (G j) (G k)) →
            (∀ k < M, ∀ e : Tile a n, (Fin.last N,e) ∉ R k) →
            ∀ {β : ℝ}, 1 ≤ β →
            let q (z : PairedHistory N a n) := repaintPairedHistory
              (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm z).1)⁻¹ z
            (∑ k ∈ Finset.range M,∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (R k) z|
              ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m +
                ∑ k ∈ Finset.range M, ∫ z, |∑ i ∈ pinnedCutInteractionsOffMatches (F.frameSupport ∪ G k) (R k),
                  pinnedInteractionLogCharge β (q z).1 (q z).2 (R k) i| ∂wilsonStationaryPairPathLaw β N := by
  obtain ⟨Q,_,Q0,_,placed⟩ :=
    pisot_refined_chart_sparse_action_buffered sigma pisot irreducible lengths a E
  refine ⟨Q,Q0,fun ε hε => ?_⟩
  obtain ⟨depth,atScale⟩ := placed ε hε
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,native⟩ := atScale m hm 0
  refine ⟨t,limit,fun n N hn hN inside => ?_⟩
  obtain ⟨_,B,F,buffer,thermal,_,pay⟩ := native n N hn hN inside
  exact ⟨B,F,fun x hx => ⟨(buffer x hx).1,by simpa using (buffer x hx).2⟩,thermal,pay⟩

/-- The original chart-supported cut estimate uses the more general
ambient estimate with every change marked on the chart. -/
theorem pisot_refined_chart_sparse_disjoint_action_and_staples
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∃ Qc : ℝ, 0 ≤ Qc ∧ ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          (∀ x ∈ Chart, 0 < x.1.val ∧ x.1.val < N) ∧
          (∀ x ∈ Chart, F.onFrameSupport.rootVertex x.2.1 =
              F.onFrameSupport.rootVertex (forward a x.2.1 x.2.2) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              β*(∫ z,F.onFrameSupport.nativeStapleClosingBill x.1.val x.2 z
                ∂wilsonStationaryPairPathLaw β N) ≤ Qc) ∧
          ∀ (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ),
            (∀ k < M, R k ⊆ Chart) → (∀ k < M, Disjoint (R k) F.frameSupport) →
            (∀ j < M, ∀ k < M, j ≠ k → Disjoint (R j) (R k)) →
            ∀ {β : ℝ}, 1 ≤ β →
            (∑ k ∈ Finset.range M,∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (R k) z|
              ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m := by
  classical
  obtain ⟨Qc,Qc0,cost⟩ := pisot_refined_chart_sparse_action_add_exterior_and_staples sigma pisot irreducible lengths a E
  refine ⟨Qc,Qc0,fun ε ε0 => ?_⟩
  obtain ⟨d,placed⟩ := cost ε ε0
  refine ⟨d,fun m hm => ?_⟩
  obtain ⟨t,lim,cut⟩ := placed m hm
  refine ⟨t,lim,fun n N hn large inside => ?_⟩
  obtain ⟨B,F,guards,staple,pay⟩ := cut n N hn large inside
  refine ⟨B,F,guards,staple,fun R M sub dis apart β hβ => ?_⟩
  have buffer (k : ℕ) (hk : k < M) (e : Tile a n) : (Fin.last N,e) ∉ R k := fun hit =>
    (Nat.lt_irrefl N) (guards _ (sub k hk hit)).2
  have mono (k : ℕ) (_ : k < M) : pinnedCutInteractionsOffMatches (F.frameSupport ∪ R k) (R k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,⟨v,hv,inside⟩,_⟩ := Finset.mem_filter.mp hi
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ inside)
  let q (z : PairedHistory N a n) := repaintPairedHistory
    (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm z).1)⁻¹ z
  have zero : (∑ k ∈ Finset.range M, ∫ z,|∑ i ∈ pinnedCutInteractionsOffMatches (F.frameSupport ∪ R k) (R k),
      pinnedInteractionLogCharge β (q z).1 (q z).2 (R k) i| ∂wilsonStationaryPairPathLaw β N) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [mono k (Finset.mem_range.mp hk)]
    simp only [Finset.sum_empty,abs_zero,integral_zero]
  have h := pay R R M sub dis apart buffer hβ
  change _ ≤ ε*lambda^m+(∑ k ∈ Finset.range M, ∫ z,|∑ i ∈ pinnedCutInteractionsOffMatches (F.frameSupport ∪ R k) (R k),
    pinnedInteractionLogCharge β (q z).1 (q z).2 (R k) i| ∂wilsonStationaryPairPathLaw β N) at h
  rwa [zero,add_zero] at h

/-- The chart edits are charged on their actual disjoint fine
addresses with the same frame throughout. -/
theorem pisot_refined_chart_sparse_disjoint_action
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          (∀ x ∈ Chart, 0 < x.1.val ∧ x.1.val < N) ∧
          ∀ (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ),
            (∀ k < M, R k ⊆ Chart) → (∀ k < M, Disjoint (R k) F.frameSupport) →
            (∀ j < M, ∀ k < M, j ≠ k → Disjoint (R j) (R k)) →
            ∀ {β : ℝ}, 1 ≤ β →
            (∑ k ∈ Finset.range M,∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (R k) z|
              ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m := by
  obtain ⟨_,_,bounds⟩ := pisot_refined_chart_sparse_disjoint_action_and_staples sigma pisot irreducible lengths a E
  intro ε ε0
  obtain ⟨depth,placed⟩ := bounds ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,lim,native⟩ := placed m hm
  refine ⟨t,lim,fun n N hn large inside => ?_⟩
  obtain ⟨B,F,guards,_,pay⟩ := native n N hn large inside
  exact ⟨B,F,guards,pay⟩

set_option maxHeartbeats 1500000 in
open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The full action of any cut *supported by the actual refined
chart* has sub-Perron mean in the common rail frame. All ambient
interactions are retained. A matched reference address is kept,
and each other address is paid by its uniformly short native return. -/
theorem pisot_refined_chart_sparse_undivided_action
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          (∀ x ∈ Chart, 0 < x.1.val ∧ x.1.val < N) ∧
          ∀ (R : Finset (PinnedLink N a n)), R ⊆ Chart → Disjoint R F.frameSupport →
            ∀ {β : ℝ}, 1 ≤ β →
            (∫ z, |heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame R z|
              ∂wilsonStationaryPairPathLaw β N) ≤ ε*lambda^m := by
  intro ε ε0
  obtain ⟨depth,placed⟩ :=
    pisot_refined_chart_sparse_disjoint_action sigma pisot irreducible lengths a E ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,native⟩ := placed m hm
  refine ⟨t,limit,fun n N hn big inside => ?_⟩
  intro Chart
  obtain ⟨B,F,guards,bill⟩ := native n N hn big inside
  refine ⟨B,F,guards,fun R sub dis β hβ => ?_⟩
  have pair (j : ℕ) (hj : j < 1) (k : ℕ) (hk : k < 1) (ne : j ≠ k) :
      Disjoint R R := False.elim (ne (by omega))
  simpa only [Finset.sum_range_one] using
    bill (fun _ => R) 1 (fun _ _ => sub) (fun _ _ => dis) pair hβ

end

end Foundations.Substitutions.WilsonTick

import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127462__k14

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 67108863
def roots : List Nat := [5569168408372237663, 10840954105876765086, 16689482172382354964, 17879013441643798552, 18437741135127445472, 18446739675730083840]
def sourceRows : List Nat := [1, 3, 7, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 31, 32, 33, 40, 43, 47, 48, 49, 56, 59, 63, 0, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 25, 26, 28, 29, 30, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => (sourceRows.getD r.val 0).testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
end MorningSuffix.Matrix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
end SixInputCompact
end PEqualNP.Outside.V_meta_127462__k14
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix SixInputCompact

def g64 : Nat := ((2^(64*26) : Nat)-1) / (2^64-1)
def g63 : Nat := ((2^(63*26) : Nat)-1) / (2^63-1)
def loMask : Nat := 2^26-1
def hiMask : Nat := 2^38-1
def every : Nat := g64 * hiMask
def scatter (w : Nat) := (g63 * (w &&& loMask)) &&& g64

abbrev K := Nat × Nat × Nat
abbrev Acc := Nat × Nat × Nat

def forceN {α : Type} (x : Nat) (k : Nat → α) : α := match x with | 0 => k 0 | q+1 => k (q+1)
def tag (w : Nat) : K :=
  (w,scatter w * hiMask,((w >>> 26) &&& hiMask)*g64)

def tags (ws : List Nat) (use : List K → Bool) : Bool :=
  (List.rec (motive := fun _ => (List K → Bool) → Bool) (fun k => k [])
    (fun w _ later k => let a := tag w
      forceN a.2.1 fun p => forceN a.2.2 fun n => later (fun tail => k ((w,p,n)::tail))) ws) use

def push {α : Type} (s : Acc) (w : K) (k : Acc → α) : α :=
  let d := w.2.1 ^^^ w.2.2
  forceN (s.1 ||| (w.2.1 &&& d)) fun f =>
  forceN (s.2.1 ||| (w.2.2 &&& d)) fun r =>
  forceN (s.2.2 ||| ((s.1 ||| s.2.1) &&& d)) fun both => k (f,r,both)

def withStats {α : Type} (items : List K) (k : Acc → α) : α :=
  (List.rec (motive := fun _ => Acc → α) k (fun a _ later acc => push acc a later) items) (0,0,0)

def downRows (f : Nat) := Matrix.collapse 1 6 f &&& g64
def downCols (f : Nat) := Matrix.collapse 64 5 f &&& hiMask
def isMarked (only : Nat) (w : K) : Bool :=
  let p := w.2.1
  let n := w.2.2
  let diff := only &&& (p ^^^ n)
  (diff &&& p) != 0 && (diff &&& n) != 0

abbrev STag := Nat × Nat × Nat × Nat × Nat
def sensList (only : Nat) (items : List K) (use : List STag → Bool) : Bool :=
  (List.rec (motive := fun _ => (List STag → Bool) → Bool) (fun f => f [])
    (fun a _ later f => let z := only &&& (a.2.1 ^^^ a.2.2)
      forceN (downRows z) fun p => forceN (downCols z) fun n =>
      later (fun xs => f ((a.1,p,n,a.2.1,a.1 >>> 26)::xs))) items) use

def edge (a b : STag) : Bool :=
  let p := a.2.1 &&& b.2.1
  let n := a.2.2.1 &&& b.2.2.1
  let vary := fun (pos neg : Nat) =>
    let y := p &&& pos
    let z := n &&& neg
    (y != 0 || z != 0) && (y != p || z != n)
  vary a.2.2.2.1 a.2.2.2.2 || vary b.2.2.2.1 b.2.2.2.2

end PEqualNP.Outside.V_meta_127462__k14.DenseFast
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix

theorem grid64_eq : g64 = Matrix.tile 64 (fun _ => 1) 26 := by decide +kernel
theorem grid63_eq : g63 = Matrix.tile 63 (fun _ => 1) 26 := by decide +kernel

theorem clip_low (w : Nat) : w &&& loMask < 2^26 :=
  Nat.and_lt_two_pow w (by decide : loMask < 2^26)
theorem clip_high (w : Nat) : (w >>> 26) &&& hiMask < 2^38 :=
  Nat.and_lt_two_pow _ (by decide : hiMask < 2^38)

theorem loBit (w i : Nat) (hi : i<26) : (w &&& loMask).testBit i = w.testBit i := by
  rw [Nat.testBit_and, loMask, Nat.testBit_two_pow_sub_one]
  simp [hi]
theorem hiBit (i : Nat) : hiMask.testBit i = decide (i<38) := by
  rw [hiMask,Nat.testBit_two_pow_sub_one]

theorem scatter_eq (w : Nat) :
    scatter w = Matrix.tile 64 (fun p => if (w &&& loMask).testBit p then 1 else 0) 26 := by
  apply Nat.eq_of_testBit_eq
  intro i
  let p := i/64
  let q := i%64
  have hq : q<64 := Nat.mod_lt _ (by decide)
  have index : 64*p+q=i := by dsimp [p,q]; omega
  let v := w &&& loMask
  change ((g63 * v) &&& g64).testBit i = (Matrix.tile 64 (fun p => if v.testBit p then 1 else 0) 26).testBit i
  simp only [grid64_eq,grid63_eq,Matrix.tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←index,Matrix.tileBit 64 (fun _=>1) (by intro; decide) 26 p q hq,
    Matrix.tileBit 64 (fun x => if (w &&& loMask).testBit x then 1 else 0)
    (by intro x; split <;> decide) 26 p q hq]
  by_cases hp : p<26
  · by_cases zero : q=0
    · rw [zero]
      have align : 64*p+0=63*p+p := by omega
      rw [align,Matrix.tileBit 63 (fun _=>w &&& loMask) (by intro; have := clip_low w; omega) 26 p p (by omega)]
      cases h : (w &&& loMask).testBit p <;> simp [hp,h]
    · have one : (1 : Nat).testBit q = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (w &&& loMask).testBit p <;> simp [hp,h,one]
  · simp [hp]

theorem posTile (w : Nat) : scatter w * hiMask =
    Matrix.tile 64 (fun p => if (w &&& loMask).testBit p then hiMask else 0) 26 := by
  rw [scatter_eq,Matrix.tileMul]
  congr 1
  funext p
  split <;> simp
theorem negTile (w : Nat) : ((w >>> 26) &&& hiMask)*g64 =
    Matrix.tile 64 (fun _ => (w >>> 26) &&& hiMask) 26 := by
  rw [Nat.mul_comm,grid64_eq,Matrix.tileMul]
  simp
theorem everyTile : every = Matrix.tile 64 (fun _=>hiMask) 26 := by
  rw [every,grid64_eq,Matrix.tileMul]
  simp

def inDomain (i : Nat) : Bool := i/64 < 26 && i%64 < 38

theorem everyBit (i : Nat) : every.testBit i = inDomain i := by
  rw [everyTile,← Nat.div_add_mod i 64]
  rw [Matrix.tileBit 64 (fun _=>hiMask) (by intro; decide) 26 _ _ (Nat.mod_lt _ (by decide)),hiBit]
  simp [inDomain,Nat.div_add_mod]

def TagOK (e : K) : Prop := ∀ i,
  e.2.1.testBit i = (inDomain i && e.1.testBit (i/64)) ∧
  e.2.2.testBit i = (inDomain i && e.1.testBit (26+i%64))

theorem tagOK (w : Nat) : TagOK (tag w) := by
  intro i
  let p := i/64
  let q := i%64
  have hq : q<64 := Nat.mod_lt _ (by decide)
  have index : 64*p+q=i := by dsimp [p,q]; omega
  change (scatter w * hiMask).testBit i = (inDomain i && w.testBit p) ∧
    (((w >>> 26) &&& hiMask)*g64).testBit i = (inDomain i && w.testBit (26+q))
  rw [posTile,negTile]
  have a := Matrix.tileBit 64 (fun j => if (w &&& loMask).testBit j then hiMask else 0)
    (by intro j; split <;> decide) 26 p q hq
  have b := Matrix.tileBit 64 (fun _ => (w >>> 26) &&& hiMask)
    (by intro; have := clip_high w; omega) 26 p q hq
  rw [index] at a b
  rw [a,b]
  change _ = ((decide (p<26) && decide (q<38)) && _) ∧ _ = ((decide (p<26) && decide (q<38)) && _)
  by_cases good : p<26
  · simp only [good,decide_true,Bool.true_and,loBit w p good,Nat.testBit_and,hiBit,Nat.testBit_shiftRight]
    cases h : w.testBit p <;> simp [h,hiBit,Nat.add_comm,Bool.and_comm]
  · simp [good]

theorem forceN_eq {α : Type} (v : Nat) (k : Nat → α) : forceN v k = k v := by cases v <;> rfl

def anyBit (s : Nat) (h : s ≠ 0) : ∃ i, s.testBit i = true := by
  by_contra! no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [no i]
end PEqualNP.Outside.V_meta_127462__k14.DenseFast
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity

def H (acc : Acc) (ws : List Nat) : Prop := ∀ p < 26, ∀ q < 38,
  (∀ w ∈ ws, w.testBit p = true → w.testBit (26+q) = false → acc.1.testBit (64*p+q) = true) ∧
  (∀ w ∈ ws, w.testBit p = false → w.testBit (26+q) = true → acc.2.1.testBit (64*p+q) = true) ∧
  (∀ a ∈ ws, ∀ b ∈ ws, a ≠ b → a.testBit p ≠ a.testBit (26+q) →
    b.testBit p ≠ b.testBit (26+q) → acc.2.2.testBit (64*p+q) = true)

theorem h_nil : H (0,0,0) [] := by simp [H]
theorem indexData {p q : Nat} (hq : q < 38) :
    (64*p+q)/64 = p ∧ (64*p+q)%64 = q := by omega

theorem tagUse {e : K} (h : TagOK e) {p q : Nat} (hp : p<26) (hq : q<38) :
    e.2.1.testBit (64*p+q) = e.1.testBit p ∧ e.2.2.testBit (64*p+q) = e.1.testBit (26+q) := by
  obtain ⟨a,b⟩ := indexData (p := p) hq
  simpa only [inDomain,a,b,hp,hq,decide_true,Bool.true_and] using h (64*p+q)

def delta (a : K) := a.2.1 ^^^ a.2.2
def sumAcc (s : Acc) (w : K) : Acc :=
  (s.1 ||| (w.2.1 &&& delta w),s.2.1 ||| (w.2.2 &&& delta w),
    s.2.2 ||| ((s.1 ||| s.2.1) &&& delta w))

theorem push_eq {α : Type} (s : Acc) (a : K) (k : Acc → α) : push s a k = k (sumAcc s a) := by
  simp [push,forceN_eq,sumAcc,delta]

theorem h_cons {s : Acc} {ws : List Nat} (old : H s ws) {e : K} (tagged : TagOK e) :
    H (sumAcc s e) (e.1 :: ws) := by
  intro p hp q hq
  obtain ⟨f,r,b⟩ := old p hp q hq
  obtain ⟨ep,eq⟩ := tagUse tagged hp hq
  let idx := 64*p+q
  have sep (w : Nat) (hw : w ∈ ws) (ne : w.testBit p ≠ w.testBit (26+q)) :
      s.1.testBit idx = true ∨ s.2.1.testBit idx = true := by
    cases h1 : w.testBit p <;> cases h2 : w.testBit (26+q)
    · exact False.elim (ne (h1.trans h2.symm))
    · exact Or.inr (r w hw h1 h2)
    · exact Or.inl (f w hw h1 h2)
    · exact False.elim (ne (h1.trans h2.symm))
  have diff : (delta e).testBit idx = (e.1.testBit p ^^ e.1.testBit (26+q)) := by
    simp [delta,idx,Nat.testBit_xor,ep,eq]
  constructor
  · intro w hw h1 h2
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [sumAcc,Nat.testBit_or,Nat.testBit_and,show _ = true from h1,ep,show (delta e).testBit (64*p+q) = true by simpa [h1,h2] using diff]
    · simp [sumAcc,Nat.testBit_or,f w hw h1 h2]
  constructor
  · intro w hw h1 h2
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [sumAcc,Nat.testBit_or,Nat.testBit_and,eq,h2,show (delta e).testBit (64*p+q) = true by simpa [h1,h2] using diff]
    · simp [sumAcc,Nat.testBit_or,r w hw h1 h2]
  · intro a ha z hz az sa sz
    simp only [sumAcc,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hz with rfl | hz
    · exact False.elim (az rfl)
    · right
      exact ⟨sep _ hz sz,by change (delta e).testBit idx = true; rw [diff]; cases i : e.1.testBit p <;> cases j : e.1.testBit (26+q) <;> simp_all⟩
    · right
      exact ⟨sep _ ha sa,by change (delta e).testBit idx = true; rw [diff]; cases i : e.1.testBit p <;> cases j : e.1.testBit (26+q) <;> simp_all⟩
    · exact Or.inl (b a ha z hz az sa sz)

theorem h_perm {s : Acc} {x y : List Nat} (perm : x.Perm y) (h : H s x) : H s y := by
  intro p hp q hq
  simpa only [← perm.mem_iff] using h p hp q hq

theorem h_withStats {items : List K} (tagsOK : ∀ e ∈ items, TagOK e) {use : Acc → Bool} {Q : Prop}
    (safe : ∀ s, H s (items.map Prod.fst) → use s = true → Q)
    (yes : withStats items use = true) : Q := by
  let iter := fun (l : List K) (s : Acc) => (List.rec (motive := fun _ => Acc → Bool) use
    (fun a _ later acc => push acc a later) l) s
  have transfer : ∀ l history s, (∀ e ∈ l, TagOK e) → H s history →
      iter l s = true → ∃ e, H e (l.map Prod.fst ++ history) ∧ use e = true := by
    intro l
    induction l with
    | nil => intro hs s _ h j; exact ⟨s,h,j⟩
    | cons a l ih =>
      intro hs s ok h j
      change push s a (iter l) = true at j
      rw [push_eq] at j
      obtain ⟨v,h1,h2⟩ := ih (a.1::hs) (sumAcc s a) (fun e he => ok e (List.mem_cons_of_mem _ he))
        (h_cons h (ok a (List.mem_cons_self ..))) j
      refine ⟨v,h_perm ?_ h1,h2⟩
      exact List.perm_middle ..
  obtain ⟨v,h1,h2⟩ := transfer items [] (0,0,0) tagsOK h_nil yes
  exact safe v (by simpa using h1) h2

end PEqualNP.Outside.V_meta_127462__k14.DenseFast
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity

def missing (s : Nat) := every ^^^ (every &&& s)
theorem missBit {s i : Nat} (h : (missing s).testBit i = true) :
    inDomain i = true ∧ s.testBit i = false := by
  simp only [missing,Nat.testBit_xor,Nat.testBit_and,everyBit] at h
  cases a : inDomain i <;> cases b : s.testBit i <;> simp_all

theorem hitIndex {i : Nat} (h : inDomain i = true) : i/64<26 ∧ i%64<38 := by
  simpa [inDomain] using h

theorem plusMask (p : Nat) (hp : p<26) : target.testBit p = true := by
  rw [show target = 2^26-1 by decide,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hp

theorem minusMask (q : Nat) : target.testBit (26+q) = false := by
  rw [show target = 2^26-1 by decide,Nat.testBit_two_pow_sub_one]
  exact decide_eq_false (by omega)

theorem fullAt {i : Nat} (hi : i<64) : full.testBit i = true := by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

theorem sense_pair {ws : List Nat} {s : Acc} (h : H s ws) {w p q : Nat} (hw : w ∈ ws)
    (hp : p<26) (hq : q<38) (off : s.2.2.testBit (64*p+q)=false)
    (ne : w.testBit p ≠ w.testBit (26+q)) :
    Sense full target ws.toFinset w p ∧ Sense full target ws.toFinset w (26+q) := by
  have agree (v) (hv : v ∈ ws.toFinset) (nw : v ≠ w) : v.testBit p = v.testBit (26+q) := by
    by_contra nd
    have hit := (h p hp q hq).2.2 w hw v (List.mem_toFinset.mp hv) nw.symm ne nd
    rw [off] at hit
    contradiction
  have fp := fullAt (i := p) (by omega)
  have fq := fullAt (i := 26+q) (by omega)
  have nn : target.testBit p ≠ target.testBit (26+q) := by rw [plusMask p hp,minusMask q]; decide
  exact ⟨⟨fp,26+q,fq,nn,agree⟩,⟨fq,p,fp,nn.symm,fun v hv nw => (agree v hv nw).symm⟩⟩

theorem jointHit {ws : List Nat} {s : Acc} (h : H s ws) {e : K} (tagged : TagOK e) (mem : e.1 ∈ ws) {i : Nat}
    (hit : (missing s.2.2 &&& (e.2.1 ^^^ e.2.2)).testBit i = true) :
    i/64<26 ∧ i%64<38 ∧ Sense full target ws.toFinset e.1 (i/64) ∧
      Sense full target ws.toFinset e.1 (26+i%64) := by
  rw [Nat.testBit_and,Nat.testBit_xor] at hit
  obtain ⟨good,different⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨valid,off⟩ := missBit good
  obtain ⟨hp,hq⟩ := hitIndex valid
  have eqi : 64*(i/64)+i%64 = i := Nat.div_add_mod i 64
  obtain ⟨yp,yn⟩ := tagged i
  simp only [valid,Bool.true_and] at yp yn
  have ne : e.1.testBit (i/64) ≠ e.1.testBit (26+i%64) := by
    intro same
    rw [yp,yn,same,Bool.xor_self] at different
    contradiction
  exact ⟨hp,hq,sense_pair h mem hp hq (by rw [eqi]; exact off) ne⟩

theorem mark_true {ws : List Nat} {s : Acc} (h : H s ws) {e : K} (tagged : TagOK e) (mem : e.1 ∈ ws)
    (yes : isMarked (missing s.2.2) e = true) : Binate full target ws.toFinset e.1 := by
  simp only [isMarked,Bool.and_eq_true,bne_iff_ne] at yes
  obtain ⟨i,hi⟩ := anyBit _ yes.1
  obtain ⟨j,hj⟩ := anyBit _ yes.2
  rw [Nat.testBit_and] at hi hj
  obtain ⟨ai,pi⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨aj,nj⟩ := Bool.and_eq_true_iff.mp hj
  obtain ⟨ip,iq,si,_⟩ := jointHit h tagged mem ai
  obtain ⟨jp,jq,sj,_⟩ := jointHit h tagged mem aj
  have di := (Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ aj)).2
  rw [Nat.testBit_xor,nj] at di
  have vi : inDomain i=true := by simp [inDomain,ip,iq]
  have vj : inDomain j=true := by simp [inDomain,jp,jq]
  obtain ⟨wi,_⟩ := tagged i
  obtain ⟨wj,_⟩ := tagged j
  simp only [vi,vj,Bool.true_and] at wi wj
  refine ⟨i/64,j/64,si,sj,(plusMask _ ip).trans (plusMask _ jp).symm,?_⟩
  rw [← wi,←wj,pi]
  cases hb : e.2.1.testBit j <;> simp_all

theorem gridIndex {i : Nat} (h : g64.testBit i = true) : ∃ p < 26, i = 64*p := by
  rw [grid64_eq,← Nat.div_add_mod i 64,Matrix.tileBit 64 (fun _=>1) (by intro; decide) 26 (i/64) (i%64) (Nat.mod_lt _ (by decide))] at h
  obtain ⟨hp,zero⟩ := Bool.and_eq_true_iff.mp h
  have z : i%64=0 := by
    by_contra ne
    have far : (1 : Nat).testBit (i%64) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    rw [far] at zero
    contradiction
  exact ⟨i/64,of_decide_eq_true hp,by omega⟩

theorem senseRow {ws : List Nat} {s : Acc} (h : H s ws) {e : K} (tagged : TagOK e) (mem : e.1 ∈ ws) {i : Nat}
    (hit : (downRows (missing s.2.2 &&& (e.2.1 ^^^ e.2.2))).testBit i = true) :
    ∃ p < 26, i=64*p ∧ Sense full target ws.toFinset e.1 p := by
  simp only [downRows,Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨p,hp,rfl⟩ := gridIndex hit.2
  obtain ⟨q,hq,ok⟩ := Matrix.collapse_witness hit.1
  have row : (q+64*p)/64=p := by omega
  have facts := jointHit h tagged mem (by simpa [Nat.one_mul] using ok)
  exact ⟨p,hp,rfl,row ▸ facts.2.2.1⟩

theorem senseCol {ws : List Nat} {s : Acc} (h : H s ws) {e : K} (tagged : TagOK e) (mem : e.1 ∈ ws) {q : Nat}
    (hit : (downCols (missing s.2.2 &&& (e.2.1 ^^^ e.2.2))).testBit q = true) :
    q<38 ∧ Sense full target ws.toFinset e.1 (26+q) := by
  simp only [downCols,Nat.testBit_and,Bool.and_eq_true,hiBit,decide_eq_true_eq] at hit
  obtain ⟨p,_,ok⟩ := Matrix.collapse_witness hit.1
  have small : (64*p+q)%64=q := by omega
  have facts := jointHit h tagged mem ok
  exact ⟨hit.2,small ▸ facts.2.2.2⟩

end PEqualNP.Outside.V_meta_127462__k14.DenseFast
namespace PEqualNP.Outside.V_meta_127462__k14.MorningSuffix.SmallMatrix
open SixInputPrefix DenseFast

def rows (w : Nat) := (tag w).2.1
def cols (w : Nat) := (tag w).2.2
def sparseTarget : Nat := every

def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws

def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget

theorem bad_mem {ws : List Nat} {w j : Nat} {mode : Bool} (hw : w∈ws)
    (yes : (failureMask mode (rows w) (cols w)).testBit j = true) : (bad mode ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons a ws ih =>
    rw [bad,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hm
    · exact Or.inl yes
    · exact Or.inr (ih hm)

theorem witness {mode : Bool} {ws : List Nat} (ok : cuts mode ws = true) :
    ∃ p q, full.testBit p=true ∧ full.testBit q=true ∧ target.testBit p=true ∧
    target.testBit q=false ∧ ∀ w∈ws, if mode then (w.testBit p=true → w.testBit q=true) else w.testBit p=w.testBit q := by
  obtain ⟨j,mj⟩ : ∃ j, every.testBit j=true ∧ (bad mode ws).testBit j=false := by
    by_contra! absent
    have eqn : sparseTarget &&& bad mode ws=sparseTarget := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases e : every.testBit i
      · simp [sparseTarget,Nat.testBit_and,e]
      · have h := absent i e
        cases v : (bad mode ws).testBit i <;> simp_all [sparseTarget,Nat.testBit_and]
    simp [cuts,eqn] at ok
  let p := j/64
  let q := j%64
  have v := (everyBit j) ▸ mj.1
  have bound : p<26 ∧ q<38 := by simpa [inDomain,p,q] using v
  have fp : full.testBit p=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
  have fq : full.testBit (26+q)=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
  have tp : target.testBit p=true := by
    rw [show target=2^26-1 by decide,Nat.testBit_two_pow_sub_one];exact decide_eq_true bound.1
  have tq : target.testBit (26+q)=false := by
    rw [show target=2^26-1 by decide,Nat.testBit_two_pow_sub_one];exact decide_eq_false (by omega)
  refine ⟨p,26+q,fp,fq,tp,tq,?_⟩
  intro w hw
  obtain ⟨yp,yn⟩ := tagOK w j
  simp only [v,Bool.true_and] at yp yn
  change (rows w).testBit j = w.testBit p at yp
  change (cols w).testBit j = w.testBit (26+q) at yn
  have miss : (failureMask mode (rows w) (cols w)).testBit j = false := by
    cases h : (failureMask mode (rows w) (cols w)).testBit j with
    | false => rfl
    | true => exact Bool.noConfusion (mj.2.symm.trans (bad_mem hw h))
  cases mode <;> cases a : w.testBit p <;> cases b : w.testBit (26+q) <;>
    simp_all [failureMask,Nat.testBit_and,Nat.testBit_xor]

theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end PEqualNP.Outside.V_meta_127462__k14.MorningSuffix.SmallMatrix
namespace PEqualNP.Outside.V_meta_127462__k14
namespace MorningSuffix.FusedDense
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (SmallMatrix.rows w) (SmallMatrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨_,_,_,_,nz⟩,total⟩ := Petersen1887.LiveSensitivity.MarkedProof.result run.binRun
  omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (SmallMatrix.sparseTarget &&& maskAll)  !=  SmallMatrix.sparseTarget) :
    SmallMatrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : SmallMatrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (SmallMatrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [SmallMatrix.bad] at ok
      | cons v vs ih =>
        rw [SmallMatrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : SmallMatrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (SmallMatrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != SmallMatrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact SmallMatrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.FusedDense
end PEqualNP.Outside.V_meta_127462__k14
namespace PEqualNP.Outside.V_meta_127462__k14.Parent62
open SixInputPrefix CircuitNormalization MorningSuffix SixInputCompact Petersen1887.LiveSensitivity

abbrev Cert := Bool × List Nat
def CertOK (ws : List Nat) (c : Cert) : Prop :=
  c.2.Nodup ∧ (∀ w ∈ c.2, w ∈ ws) ∧
  (∀ a ∈ c.2, ∀ b ∈ c.2, a < b → Clash full target ws.toFinset a b) ∧
  (c.1 = true → ∀ w ∈ c.2, Binate full target ws.toFinset w)

def Stable (a b z : Nat) : Prop := ∀ r q, full.testBit r = full.testBit q →
  a.testBit r = a.testBit q → b.testBit r = b.testBit q → z.testBit r = z.testBit q

theorem stableUnary (a : Nat) : Stable a a (inverter full a) := by
  intro r q d x _
  simp only [inverter,Nat.testBit_xor,Nat.testBit_and,d,x]

theorem stableBinary (a b : Nat) (op : Bool) : Stable a b (gateOut full op a b) := by
  intro r q d x y
  cases op <;> simp only [gateOut,ite_true,ite_false,Bool.false_eq_true,Nat.testBit_and,Nat.testBit_or,d,x,y]

def survivors (c : Cert) (a b : Nat) : List Nat := c.2.filter (fun x => x != a && x != b)
def rank (c : Cert) (a b : Nat) : Nat := (survivors c a b).length+c.1.toNat
def ranks (cs : List Cert) (a b : Nat) : Nat := cs.foldr (fun c n => max (rank c a b) n) 0

theorem keepSense {ws : List Nat} {z a b w r : Nat} {ka kb : Bool} (ha : a∈ws) (hb : b∈ws)
    (wa : w≠a) (wb : w≠b) (stable : Stable a b z)
    (h : Sense full target ws.toFinset w r) : Sense full target (child ws z a b ka kb).toFinset w r := by
  obtain ⟨dr,q,dq,ne,agree⟩ := h
  refine ⟨dr,q,dq,ne,?_⟩
  intro v mem neq
  have mc := List.mem_toFinset.mp mem
  have hx : v=z ∨ v∈ws := (memChild.mp mc).imp_right (fun h => h.1)
  rcases hx with rfl | raw
  · exact stable r q (dr.trans dq.symm) (agree _ (List.mem_toFinset.mpr ha) wa.symm) (agree _ (List.mem_toFinset.mpr hb) wb.symm)
  · exact agree _ (List.mem_toFinset.mpr raw) neq

theorem inChild {ws : List Nat} {z a b w : Nat} {ka kb : Bool} (hw : w∈ws)
    (wa : w≠a) (wb : w≠b) : w∈child ws z a b ka kb := by
  exact memChild.mpr (Or.inr ⟨hw,Or.inl wa,Or.inl wb⟩)

theorem rank_le {ws : List Nat} {z a b : Nat} {ka kb : Bool} (c : Cert) (good : CertOK ws c)
    (ha : a∈ws) (hb : b∈ws) (stable : Stable a b z) {bin inv : Nat}
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    rank c a b + (child ws z a b ka kb).toFinset.card ≤ bin+2 := by
  obtain ⟨p,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨col,small,proper,marked,nonzero⟩,total⟩ := MarkedProof.result run.binRun
  let l := survivors c a b
  have nd : l.Nodup := good.1.filter _
  have info {w : Nat} (hw : w ∈ l.toFinset) :
      w∈c.2 ∧ w≠a ∧ w≠b := by
    have mem := List.mem_filter.mp (List.mem_toFinset.mp hw : w∈survivors c a b)
    exact ⟨mem.1, bne_iff_ne.mp (Bool.and_eq_true_iff.mp mem.2).1, bne_iff_ne.mp (Bool.and_eq_true_iff.mp mem.2).2⟩
  have kept {w : Nat} (hw : w∈l.toFinset) :
      w∈(child ws z a b ka kb).toFinset :=
    List.mem_toFinset.mpr (inChild (good.2.1 _ (info hw).1) (info hw).2.1 (info hw).2.2)
  have trans {w row} (hw : w ∈ l.toFinset) :
      Sense full target ws.toFinset w row → Sense full target (child ws z a b ka kb).toFinset w row :=
    keepSense ha hb (info hw).2.1 (info hw).2.2 stable
  have apart {x y : Nat} (hx : x∈l.toFinset) (hy : y∈l.toFinset) (lt : x<y) : col x≠col y := by
    obtain ⟨neq,r,q,xr,yr,xq,yq,diff⟩ := good.2.2.1 x (info hx).1 y (info hy).1 lt
    exact proper x (kept hx) y (kept hy) ⟨neq,r,q,trans hx xr,trans hy yr,trans hx xq,trans hy yq,diff⟩
  have first {w : Nat} (hw : w ∈ l.toFinset) : c.1.toNat ≤ col w := by
    cases hc : c.1 with
    | false => exact Nat.zero_le _
    | true =>
      obtain ⟨r,q,hr,hq,same,diff⟩ := good.2.2.2 hc _ (info hw).1
      exact marked _ (kept hw) ⟨r,q,trans hw hr,trans hw hq,same,diff⟩
  let f : l.toFinset → Fin (m-c.1.toNat) := fun w => ⟨col w.val-c.1.toNat,by
    have := first w.property; have := small w.val (kept w.property); omega⟩
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    have he := congrArg Fin.val eq
    change col x.val-c.1.toNat=col y.val-c.1.toNat at he
    have hx := first x.property
    have hy := first y.property
    rcases lt_trichotomy x.val y.val with h|h|h
    · have n := apart x.property y.property h; omega
    · exact h
    · have n := apart y.property x.property h; omega
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nd] at card
  change p ≤ bin at fit
  change m + (child ws z a b ka kb).toFinset.card ≤ p+2 at total
  change l.length + c.1.toNat + _ ≤ _
  have one : c.1.toNat ≤ 1 := by cases c.1 <;> decide
  omega

theorem ranks_le {ws : List Nat} {z a b : Nat} {ka kb : Bool} {cs : List Cert}
    (good : ∀ c∈cs, CertOK ws c) (ha : a∈ws) (hb : b∈ws) (stable : Stable a b z) {bin inv : Nat}
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    ranks cs a b + (child ws z a b ka kb).toFinset.card ≤ bin+2 := by
  induction cs with
  | nil =>
    obtain ⟨p,u,fit,_,run⟩ := pos
    obtain ⟨m,⟨_,_,_,_,nz⟩,total⟩ := MarkedProof.result run.binRun
    change p ≤ bin at fit
    change m + (child ws z a b ka kb).toFinset.card ≤ p+2 at total
    change 0 + _ ≤ bin+2
    omega
  | cons c cs ih =>
    have h := rank_le c (good c (List.mem_cons_self ..)) ha hb stable pos
    have t := ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
    change max (rank c a b) (ranks cs a b) + _ ≤ _
    omega

end PEqualNP.Outside.V_meta_127462__k14.Parent62
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity Parent62

def toSensor (only : Nat) (a : K) : STag :=
  let z := only &&& (a.2.1 ^^^ a.2.2)
  (a.1,downRows z,downCols z,a.2.1,a.1 >>> 26)
def SensorOK (ws : List Nat) (e : STag) : Prop :=
  (∀ i, e.2.1.testBit i = true → ∃ p < 26, i=64*p ∧ Sense full target ws.toFinset e.1 p ∧
    e.2.2.2.1.testBit i = e.1.testBit p) ∧
  (∀ i, e.2.2.1.testBit i = true → Sense full target ws.toFinset e.1 (26+i) ∧
    e.2.2.2.2.testBit i = e.1.testBit (26+i))

theorem sensorOK_of {ws acc a} (h : H acc ws) (tagged : TagOK a) (mem : a.1∈ws) :
    SensorOK ws (toSensor (missing acc.2.2) a) := by
  constructor
  · intro i hi
    obtain ⟨p,hp,rfl,sense⟩ := senseRow h tagged mem hi
    refine ⟨p,hp,rfl,sense,?_⟩
    have bits := (tagUse tagged hp (q:=0) (by decide)).1
    change a.2.1.testBit (64*p) = a.1.testBit p
    simpa only [Nat.add_zero] using bits
  · intro i hi
    have sense := (senseCol h tagged mem hi).2
    exact ⟨sense,by simp [toSensor,Nat.testBit_shiftRight,Nat.add_comm]⟩

theorem offBit {a b : Nat} (h : a &&& b ≠ a) : ∃ i, a.testBit i=true ∧ b.testBit i=false := by
  by_contra! no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : a.testBit i
  · rfl
  · have n := no i e
    cases hb : b.testBit i <;> simp_all

def pairVar (p n ap an : Nat) : Bool :=
  let y := p &&& ap
  let z := n &&& an
  (y != 0 || z != 0) && (y != p || z != n)

theorem pairVar_ok {ws : List Nat} {a b : STag} (av : SensorOK ws a) (bv : SensorOK ws b)
    (ok : pairVar (a.2.1 &&& b.2.1) (a.2.2.1 &&& b.2.2.1) a.2.2.2.1 a.2.2.2.2 = true) :
    ∃ r q, Sense full target ws.toFinset a.1 r ∧ Sense full target ws.toFinset b.1 r ∧
      Sense full target ws.toFinset a.1 q ∧ Sense full target ws.toFinset b.1 q ∧
      a.1.testBit r ≠ a.1.testBit q := by
  let p:=a.2.1 &&& b.2.1
  let n:=a.2.2.1 &&& b.2.2.1
  have pos (i) (hit : p.testBit i=true) : ∃ r, Sense full target ws.toFinset a.1 r ∧
      Sense full target ws.toFinset b.1 r ∧ a.2.2.2.1.testBit i = a.1.testBit r := by
    obtain ⟨ai,bi⟩ := Bool.and_eq_true_iff.mp (show (a.2.1.testBit i && b.2.1.testBit i)=true by simpa [p,Nat.testBit_and] using hit)
    obtain ⟨x,_,ex,sx,word⟩ := av.1 i ai
    obtain ⟨y,_,ey,sy,_⟩ := bv.1 i bi
    have e : x=y := by omega
    exact ⟨x,sx,e ▸ sy,word⟩
  have neg (i) (hit : n.testBit i=true) : Sense full target ws.toFinset a.1 (26+i) ∧
      Sense full target ws.toFinset b.1 (26+i) ∧ a.2.2.2.2.testBit i = a.1.testBit (26+i) := by
    obtain ⟨ai,bi⟩ := Bool.and_eq_true_iff.mp (show (a.2.2.1.testBit i && b.2.2.1.testBit i)=true by simpa [n,Nat.testBit_and] using hit)
    exact ⟨(av.2 i ai).1,(bv.2 i bi).1,(av.2 i ai).2⟩
  change pairVar p n _ _ = true at ok
  simp only [pairVar,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
  have high : ∃ r, Sense full target ws.toFinset a.1 r ∧ Sense full target ws.toFinset b.1 r ∧ a.1.testBit r=true := by
    rcases ok.1 with h|h
    · obtain ⟨i,hi⟩ := anyBit _ h
      rw [Nat.testBit_and] at hi
      obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp hi
      obtain ⟨r,sa,sb,eq⟩ := pos i hp
      exact ⟨r,sa,sb,eq ▸ hv⟩
    · obtain ⟨i,hi⟩ := anyBit _ h
      rw [Nat.testBit_and] at hi
      obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp hi
      obtain ⟨sa,sb,eq⟩ := neg i hp
      exact ⟨26+i,sa,sb,eq ▸ hv⟩
  have low : ∃ r, Sense full target ws.toFinset a.1 r ∧ Sense full target ws.toFinset b.1 r ∧ a.1.testBit r=false := by
    rcases ok.2 with h|h
    · obtain ⟨i,hp,hv⟩ := offBit h
      obtain ⟨r,sa,sb,eq⟩ := pos i hp
      exact ⟨r,sa,sb,eq ▸ hv⟩
    · obtain ⟨i,hp,hv⟩ := offBit h
      obtain ⟨sa,sb,eq⟩ := neg i hp
      exact ⟨26+i,sa,sb,eq ▸ hv⟩
  obtain ⟨r,ar,br,hr⟩ := high
  obtain ⟨q,aq,bq,hq⟩ := low
  exact ⟨r,q,ar,br,aq,bq,by rw [hr,hq]; decide⟩

theorem edge_ok {ws : List Nat} {a b : STag} (av : SensorOK ws a) (bv : SensorOK ws b)
    (ne : a.1 ≠ b.1) (ok : edge a b = true) : Clash full target ws.toFinset a.1 b.1 := by
  change (pairVar _ _ a.2.2.2.1 a.2.2.2.2 || pairVar _ _ b.2.2.2.1 b.2.2.2.2)=true at ok
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · obtain ⟨r,q,ar,br,aq,bq,d⟩ := pairVar_ok av bv h
    exact ⟨ne,r,q,ar,br,aq,bq,Or.inl d⟩
  · have hh : pairVar (b.2.1 &&& a.2.1) (b.2.2.1 &&& a.2.2.1) b.2.2.2.1 b.2.2.2.2 = true := by
      simpa only [Nat.and_comm b.2.1 a.2.1,Nat.and_comm b.2.2.1 a.2.2.1] using h
    obtain ⟨r,q,br,ar,bq,aq,d⟩ := pairVar_ok bv av hh
    exact ⟨ne,r,q,ar,br,aq,bq,Or.inr d⟩

end PEqualNP.Outside.V_meta_127462__k14.DenseFast
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix SixInputCompact Parent62 Petersen1887.LiveSensitivity

theorem tags_eq {ws : List Nat} {use : List K → Bool} : tags ws use = use (ws.map tag) := by
  induction ws generalizing use with
  | nil => rfl
  | cons w ws ih =>
    change (forceN (tag w).2.1 fun p => forceN (tag w).2.2 fun n =>
      tags ws (fun xs => use ((w,p,n)::xs))) = _
    rw [forceN_eq,forceN_eq,ih]
    rfl

theorem sensList_eq {only ds use} : sensList only ds use = use (ds.map (toSensor only)) := by
  induction ds generalizing use with
  | nil => rfl
  | cons a ds ih =>
    let z := only &&& (a.2.1 ^^^ a.2.2)
    change (forceN (downRows z) fun p => forceN (downCols z) fun n =>
      sensList only ds (fun l => use ((a.1,p,n,a.2.1,a.1 >>> 26)::l))) = _
    rw [forceN_eq,forceN_eq,ih]
    rfl

def checkSensors (ss : List STag) : Bool :=
  ss.all (fun a => ss.all (fun b => b.1 ≤ a.1 || edge a b))

def selectedCheck (m : Nat) (flag : Bool) (ds : List K) : Bool :=
  (!flag || ds.all (isMarked m)) &&
  (ds.length ≤ 1 || sensList m ds checkSensors)

def rawCert (ws : List Nat) (c : Cert) : Bool :=
  decide c.2.Nodup && c.2.all ws.contains && tags ws (fun ts =>
    withStats ts fun acc => selectedCheck (missing acc.2.2) c.1 (ts.filter (fun e => c.2.contains e.1)))

theorem small_same {α : Type} {xs : List α} {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (n : xs.length ≤ 1) : a=b := by
  cases xs with
  | nil => cases ha
  | cons x xs =>
    cases xs with
    | nil => exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
    | cons y ys => simp at n

theorem rawCert_ok {ws : List Nat} {c : Cert} (yes : rawCert ws c = true) : CertOK ws c := by
  simp only [rawCert,tags_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at yes
  obtain ⟨⟨nd,sub⟩,checked⟩ := yes
  have goodTags : ∀ e∈ws.map tag, TagOK e := by
    intro e he; obtain ⟨w,_,rfl⟩ := List.mem_map.mp he; exact tagOK w
  apply h_withStats goodTags _ checked
  intro acc hs ok
  have hw : (ws.map tag).map Prod.fst = ws := by
    simp only [List.map_map]; change ws.map id = ws; simp
  rw [hw] at hs
  let sel := (ws.map tag).filter (fun e => c.2.contains e.1)
  let only := missing acc.2.2
  have here {w : Nat} (h : w ∈ c.2) : tag w ∈ sel := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map_of_mem (sub _ h),List.contains_iff_mem.mpr h⟩
  have signed : (!c.1 || sel.all (isMarked only))=true := (Bool.and_eq_true_iff.mp ok).1
  have pairs : (decide (sel.length≤1) || sensList only sel checkSensors)=true := (Bool.and_eq_true_iff.mp ok).2
  refine ⟨nd,sub,?_,?_⟩
  · intro a ha b hb lt
    rcases Bool.or_eq_true_iff.mp pairs with small | checkedPairs
    · have e := congrArg Prod.fst (small_same (here ha) (here hb) (of_decide_eq_true small))
      exact False.elim ((Nat.ne_of_lt lt) e)
    · rw [sensList_eq] at checkedPairs
      have ma := List.mem_map_of_mem (f:=toSensor only) (here ha)
      have mb := List.mem_map_of_mem (f:=toSensor only) (here hb)
      let sa := toSensor only (tag a)
      let sb := toSensor only (tag b)
      have ed : edge sa sb = true := by
        exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checkedPairs _ ma) _ mb)).resolve_left
          (by change decide (b≤a) ≠ true; simp [Nat.not_le.mpr lt])
      exact edge_ok (sensorOK_of hs (tagOK a) (sub _ ha)) (sensorOK_of hs (tagOK b) (sub _ hb)) (Nat.ne_of_lt lt) ed
  · intro mark w hw
    have all := (Bool.or_eq_true_iff.mp signed).resolve_left (by simp [mark])
    exact mark_true hs (tagOK w) (sub _ hw) (List.all_eq_true.mp all _ (here hw))

theorem certClosed {s : State} {c : Cert} (nd : s.words.Nodup) (good : CertOK s.words c)
    (over : s.bin+2 < s.words.length+c.2.length+c.1.toNat) : ¬Possible full target s := by
  rintro ⟨b,u,upper,_,run⟩
  obtain ⟨m,⟨col,small,proper,marked,nz⟩,fit⟩ := MarkedProof.result run.binRun
  have keep {w : Nat} (h : w∈c.2.toFinset) : w∈s.words.toFinset :=
    List.mem_toFinset.mpr (good.2.1 w (List.mem_toFinset.mp h))
  have apart {x y : Nat} (hx : x∈c.2.toFinset) (hy : y∈c.2.toFinset) (lt : x<y) : col x ≠ col y :=
    proper x (keep hx) y (keep hy) (good.2.2.1 x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) lt)
  have first {w : Nat} (hw : w ∈ c.2.toFinset) : c.1.toNat ≤ col w := by
    cases hc : c.1 with
    | false => exact Nat.zero_le _
    | true => exact marked _ (keep hw) (good.2.2.2 hc _ (List.mem_toFinset.mp hw))
  let f : c.2.toFinset → Fin (m-c.1.toNat) := fun w => ⟨col w.val-c.1.toNat,by
    have := first w.property; have := small w.val (keep w.property); omega⟩
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    have e := congrArg Fin.val eq
    change col x.val-c.1.toNat=col y.val-c.1.toNat at e
    have hx := first x.property
    have hy := first y.property
    rcases lt_trichotomy x.val y.val with h|h|h
    · have n := apart x.property y.property h; omega
    · exact h
    · have n := apart y.property x.property h; omega
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup good.1] at card
  rw [List.toFinset_card_of_nodup nd] at fit
  have one : c.1.toNat ≤ 1 := by cases c.1 <;> decide
  omega

def chainHint (s : State) (code : Nat) : Bool :=
  let rs := extractRows (2*(2^s.inv)) (code/4)
  chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)

theorem chainHint_ok {s : State} {code : Nat} (h : chainHint s code = true) : ¬Possible full target s := by
  rintro ⟨b,u,_,ufit,run⟩
  obtain ⟨ch,hi⟩ := Bool.and_eq_true_iff.mp h
  have lo := of_decide_eq_true hi
  have bound := checked_chain_bound run ch
  have p := Nat.pow_le_pow_right (by decide : 0<2) ufit
  omega

def fastHint (s : State) (code : Nat) : Bool :=
  if code.testBit 0 then
    let c : Cert := (code.testBit 1,wordsFor s.words (code/4))
    decide s.words.Nodup && s.bin+2 < s.words.length+c.2.length+c.1.toNat && rawCert s.words c
  else chainHint s code

theorem fastHint_ok {s code} (h : fastHint s code = true) : ¬Possible full target s := by
  unfold fastHint at h
  split at h
  · obtain ⟨both,check⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨nd,over⟩ := Bool.and_eq_true_iff.mp both
    exact certClosed (of_decide_eq_true nd) (rawCert_ok check) (of_decide_eq_true over)
  · exact chainHint_ok h
end PEqualNP.Outside.V_meta_127462__k14.DenseFast
namespace PEqualNP.Outside.V_meta_127462__k14.DenseFast
open SixInputPrefix MorningSuffix SixInputCompact

def selectChain (s : State) : Nat :=
  let accum := (List.rec (motive := fun _ => Nat → Nat → (Nat × Nat)) (fun a b => (a,b))
    (fun w _ more a b => let e := tag w
      forceN (e.2.1 ^^^ e.2.2) fun d => forceN (a ||| (e.2.1 &&& d)) fun a' =>
      forceN (b ||| (e.2.2 &&& d)) fun b' => more a' b') s.words) 0 0
  let f := missing accum.1
  let back := missing accum.2
  let bridge := back &&& (downRows f * hiMask) &&& (downCols f * g64)
  let index :=  bridge.log2
  let p2 := index/64
  let q1 := Nat.mod index 64
  let p0 := (f &&& (g64 <<< q1)).log2 / 64
  let q3 := ((f >>> (64*p2)) &&& hiMask).log2
  4*(p0+64*((26+q1)+64*(p2+64*(26+q3))))

end PEqualNP.Outside.V_meta_127462__k14.DenseFast

namespace PEqualNP.Outside.V_meta_127462__k14.Auto62
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity

end PEqualNP.Outside.V_meta_127462__k14.Auto62

namespace PEqualNP.Outside.V_meta_127462__k14.Compact62
open SixInputPrefix MorningSuffix SixInputCompact

def pageWord (pages : Array (Array Nat)) (i : Nat) : Nat :=
  ((pages[i / 48]?.getD #[])[i % 48]?).getD 0

def packedBits (pages : Nat → Nat) (offset width : Nat) : Nat :=
  let j := offset / 60
  let r := offset % 60
  let lo := pages j >>> r
  let hi := if r+width > 60 then (pages (j+1)) <<< (60-r) else 0
  (lo ||| hi) &&& (2^width - 1)

def hashS (s : State) : Nat :=
  s.words.foldl (fun h w => h*33 + w%65521) (s.inv+7)

theorem binaryNine {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b := by
  by_contra! h
  have chk : DenseFast.fastHint (rootState 8 0) 175 = true := by decide +kernel
  exact DenseFast.fastHint_ok (s := rootState 8 u) (code := 175) chk ⟨b,u,by change b≤8; omega,le_rfl,run⟩

theorem twoNot {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 2 ≤ u := by
  have bound := checked_chain_bound (r := 0) (xs := [29,2,47]) run (by decide +kernel)
  have two : successiveDrops target 0 [29,2,47] = 2 := by decide +kernel
  rw [two] at bound
  by_contra! h
  have vals : u=0 ∨ u=1 := by omega
  rcases vals with rfl | rfl <;> simp_all

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem minimum (a : ¬ Possible full target (rootState 11 2))
    (d : ¬ Possible full target (rootState 10 3))
    (e : ¬ Possible full target (rootState 9 4))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (9872885456419391626 : Nat).testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have equality : ∀ i : Fin 64, (9872885456419391626 : Nat).testBit (tableIndex (fun j : Fin 6 => (sourceRows.getD i.val 0).testBit j.val)) = target.testBit i.val := by decide +kernel
  obtain ⟨b,u,total,run⟩ := initial fan (fun i => (eval _).trans (equality i))
  have bin := binaryNine run
  have neg := twoNot run
  by_contra! small
  by_cases hu : u ≤ 2
  · exact a ⟨b,u,by change b≤11; omega,hu,run⟩
  by_cases hv : u ≤ 3
  · exact d ⟨b,u,by change b≤10; omega,hv,run⟩
  exact e ⟨b,u,by change b≤9; omega,by change u≤4; omega,run⟩
end PEqualNP.Outside.V_meta_127462__k14.Compact62
namespace PEqualNP.Outside.V_meta_127462__k14.Parent62
open SixInputPrefix CircuitNormalization MorningSuffix SixInputCompact

def restrictedFlags (cs : List Cert) (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat))
    (a b : Nat × Nat) (z : Nat) (options : List (Bool × Bool)) : List State :=
  let low := ranks cs a.1 b.1
  let n := (FusedDense.rest ds a.1 b.1).length
  FusedDense.flags ws bin inv ds a b z (options.filter (fun x => low + FusedDense.count n a.1 b.1 x.1 x.2 ≤ bin+2))

theorem restrictedFlags_keep {cs : List Cert} {ws : List Nat} {bin inv a b z : Nat} {mode : Bool}
    {options : List (Bool × Bool)} {t : State} (nd : ws.Nodup)
    (good : ∀ c∈cs, CertOK ws c) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (stable : Stable a b z)
    (hit : t∈FusedDense.flags ws bin inv (FusedDense.bank mode ws) (a,FusedDense.mask mode a) (b,FusedDense.mask mode b) z options)
    (pos : Possible full target t) :
    t∈restrictedFlags cs ws bin inv (FusedDense.bank mode ws) (a,FusedDense.mask mode a) (b,FusedDense.mask mode b) z options := by
  obtain ⟨⟨ka,kb⟩,member,eq⟩ := List.mem_filterMap.mp hit
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),List.mem_filter.mpr ⟨member,?_⟩,eq⟩
  have et : t = ⟨child ws z a b ka kb,bin,inv⟩ := by
    dsimp only at eq
    split at eq
    · cases eq
    · split at eq
      · cases eq
      · exact (Option.some.inj eq).symm
  have h := ranks_le good ha hb stable (et ▸ pos)
  rw [FusedDense.childSize (mode := mode) nd ha hb fresh] at h
  exact decide_eq_true h

def constrained (s : State) (cs : List Cert) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=FusedDense.bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then restrictedFlags cs s.words s.bin u ds a a z FusedDense.oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=FusedDense.bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then restrictedFlags cs s.words (s.bin-1) s.inv ds a b z FusedDense.bothFlags else []) else [])

theorem constrained_keep {s t : State} {cs : List Cert} (nd : s.words.Nodup)
    (good : ∀ c∈cs, CertOK s.words c) (member : t∈FusedDense.children s) (pos : Possible full target t) :
    t∈constrained s cs := by
  rcases List.mem_append.mp member with un | bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨a,am,hit⟩ := List.mem_flatMap.mp un
    refine List.mem_flatMap.mpr ⟨a,am,?_⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp am
    by_cases h : allowed full s.words (inverter full x) = true
    · simp only [h,ite_true] at hit ⊢
      exact restrictedFlags_keep nd good hx hx (by simpa [allowed] using (Bool.and_eq_true_iff.mp h).2) (stableUnary x) hit pos
    · simp [h] at hit
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨a,am,hit⟩ := List.mem_flatMap.mp bi
    refine List.mem_flatMap.mpr ⟨a,am,?_⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp am
    obtain ⟨b,bm,hit⟩ := List.mem_flatMap.mp hit
    refine List.mem_flatMap.mpr ⟨b,bm,?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp bm
    by_cases order : y<x
    · simp only [order,ite_true] at hit ⊢
      obtain ⟨op,hm,hit⟩ := List.mem_flatMap.mp hit
      refine List.mem_flatMap.mpr ⟨op,hm,?_⟩
      by_cases h : allowed full s.words (gateOut full op x y) = true
      · simp only [h,ite_true] at hit ⊢
        exact restrictedFlags_keep nd good hx hy (by simpa [allowed] using (Bool.and_eq_true_iff.mp h).2) (stableBinary x y op) hit pos
      · simp [h] at hit
    · simp [order] at hit

def certOfCode (ws : List Nat) (x : Nat) : Cert := (x.testBit 0,wordsFor ws (x/2))

end PEqualNP.Outside.V_meta_127462__k14.Parent62

namespace PEqualNP.Outside.V_meta_127462__k14.Streams62
open CircuitNormalization SixInputPrefix MorningSuffix SixInputCompact Compact62 Parent62

def forceValue {α : Type} (x : Nat) (use : Nat → α) : α :=
  match x with | 0 => use 0 | k+1 => use (k+1)
theorem forceValue_eq {α : Type} (x : Nat) (use : Nat → α) : forceValue x use = use x := by cases x <;> rfl

def forceWords {α : Type} (xs : List Nat) (use : List Nat → α) : α :=
  (List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun w _ later next => forceValue w fun v => later (fun rest => next (v::rest))) xs) use

theorem forceWords_eq {α : Type} (xs : List Nat) (use : List Nat → α) : forceWords xs use = use xs := by
  induction xs generalizing use with
  | nil => rfl
  | cons w ws ih =>
    change forceValue w (fun v => forceWords ws (fun rest => use (v::rest))) = _
    rw [forceValue_eq,ih]

def forceState {α : Type} (s : State) (k : State → α) :=
  forceValue s.bin fun b => forceValue s.inv fun u => forceWords s.words fun ws => k ⟨ws,b,u⟩
theorem forceState_eq {α : Type} (s : State) (k : State → α) : forceState s k = k s := by
  simp [forceState,forceValue_eq,forceWords_eq]

def nextToken (s : State) (v : Nat) : State :=
  if v < 32 then
    let a := s.words.getD (v/2) 0
    let keep := v.testBit 0
    ⟨child s.words (inverter full a) a a keep keep,s.bin,s.inv-1⟩
  else
    let p := (v-32)/8
    let ai := (Nat.sqrt (8*p+1)+1)/2
    let bi := p-ai*(ai-1)/2
    let a := s.words.getD ai 0
    let b := s.words.getD bi 0
    let z := gateOut full (v.testBit 2) a b
    ⟨child s.words z a b (v.testBit 0) (v.testBit 1),s.bin-1,s.inv⟩

def ptrBank (prev : Nat → Option State) (pages : Nat → Nat) (w tw n i : Nat) : Option State :=
  if i<n then
    forceValue (packedBits pages (i*w) w) fun code =>
      (prev (code >>> tw)).map fun s => forceState s (fun t => nextToken t (code &&& (2^tw-1)))
  else none

def bucketStart (ptrs : Nat → Nat) (nb width : Nat) (s : State) : Nat :=
  packedBits ptrs ((hashS s % nb)*width) width

abbrev ANSBook := (Nat → Nat) × (Nat → Nat)
def modelAt (books : Array ANSBook) (i : Nat) : ANSBook := books[i]?.getD (fun _ => 0,fun _ => 0)

def pick (ents : Nat → Nat) (slot : Nat) : Nat → Nat → Nat
  | 0,i => ents i
  | t+1,i => forceValue (ents i) fun e =>
    if slot < ((e >>> 14) &&& 8191)+(e &&& 16383) then e else pick ents slot t (i+1)
def readANS {α : Type} (b : ANSBook) (x : Nat) (use : Nat → Nat → α) : α :=
  forceValue (x &&& 8191) fun slot =>
  forceValue (pick b.1 slot 128 (b.2 (slot >>> 7))) fun e =>
  forceValue ((x >>> 13)*(e &&& 16383)+slot-((e >>> 14) &&& 8191)) (use (e >>> 27))

def readPair (b : ANSBook) (x : Nat) : Nat × Nat := readANS b x Prod.mk

def readParents (b : ANSBook) (ws : List Nat) : Nat → Nat → List Cert × Nat
  | 0,x => ([],x)
  | k+1,x =>
    let (c,tail) := readPair b x
    let (cs,rest) := readParents b ws k tail
    (certOfCode ws c::cs,rest)

def chunkAt (pages : Array (Array (List Nat))) (i : Nat) : List Nat :=
  ((pages[i/24]?.getD #[])[i%24]?).getD []

def joinWords (xs : List Nat) : Nat := xs.foldr (fun v high => v ||| (high <<< 60)) 0

def edgeContext (s : State) := min 7 (s.bin+2-s.words.length) + (if s.inv==1 then 8 else 0)

def tagOK (next : Nat → Option State) (seek : State → Nat) (s : State) (sym : Nat) : Bool :=
  if sym.testBit 0 then
    if sym==1 then s.inv==1 && DenseFast.chainHint s (DenseFast.selectChain s)
    else DenseFast.fastHint s (sym/2)
  else decide (next (seek s + sym/2) = some s)

theorem tagOK_sound {next seek s sym} (safe : ∀ i v, next i = some v → ¬Possible full target v)
    (h : tagOK next seek s sym = true) : ¬Possible full target s := by
  unfold tagOK at h
  split at h
  · split at h
    · exact DenseFast.chainHint_ok (Bool.and_eq_true_iff.mp h).2
    · exact DenseFast.fastHint_ok h
  · exact safe _ _ (of_decide_eq_true h)

def edgeStream (books : Array ANSBook) (next : Nat → Option State) (seek : State → Nat) :
    List State → Nat → Option Nat
  | [],x => some x
  | s::ss,x => forceState s fun t =>
    let (code,rest) := readPair (modelAt books (edgeContext t)) x
    if tagOK next seek t code then edgeStream books next seek ss rest else none

theorem edgeStream_ok {books next seek ss x y} (safe : ∀ i v, next i = some v → ¬Possible full target v)
    (h : edgeStream books next seek ss x = some y) : ∀ s∈ss, ¬Possible full target s := by
  induction ss generalizing x with
  | nil => simp
  | cons s ss ih =>
    rw [edgeStream,forceState_eq] at h
    dsimp only at h
    split at h
    · rename_i yes
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · exact tagOK_sound safe yes
      · exact ih h z tail
    · contradiction

def rowStream (books : Array ANSBook) (next : Nat → Option State) (seek : State → Nat) (s : State) (x : Nat) : Option Nat :=
  forceState s fun t =>
    let (n,y) := readPair (modelAt books 16) x
    let (cs,start) := readParents (modelAt books 17) t.words (min 6 n) y
    if !doneAt target t && (decide t.words.Nodup && cs.all (DenseFast.rawCert t.words)) then
      edgeStream books next seek (constrained t cs) start else none

theorem rowStream_ok {books next seek s x y} (safe : ∀ i v, next i = some v → ¬Possible full target v)
    (h : rowStream books next seek s x = some y) : ¬Possible full target s := by
  rw [rowStream,forceState_eq] at h
  dsimp only at h
  split at h
  · rename_i allowed
    obtain ⟨fresh,valid⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp valid
    intro run
    rcases FusedDense.complete run with terminal | ⟨ch,hit,r⟩
    · simp [terminal] at fresh
    · exact edgeStream_ok safe h ch (constrained_keep (of_decide_eq_true nd)
        (fun c hc => DenseFast.rawCert_ok (List.all_eq_true.mp all c hc)) hit r) r
  · contradiction

def blockStream (books : Array ANSBook) (bank next : Nat → Option State) (seek : State → Nat) :
    Nat → Nat → Nat → Bool
  | _,0,_ => true
  | i,k+1,x => match bank i with
    | none => false
    | some s => match rowStream books next seek s x with
      | none => false
      | some y => blockStream books bank next seek (i+1) k y

theorem blockStream_ok {books bank next seek start len x} (safe : ∀ i v, next i = some v → ¬Possible full target v)
    (h : blockStream books bank next seek start len x = true) : SafeN bank start len := by
  induction len generalizing start x with
  | zero => intro i lo hi; omega
  | succ k ih =>
    unfold blockStream at h
    split at h
    · contradiction
    · rename_i s eq
      split at h
      · contradiction
      · rename_i y ok
        intro i lo hi v hv
        by_cases e : i=start
        · subst i; rw [eq] at hv
          exact Option.some.inj hv ▸ rowStream_ok safe ok
        · exact ih h i (by omega) (by omega) v hv

end PEqualNP.Outside.V_meta_127462__k14.Streams62
namespace PEqualNP.Outside.V_meta_127462__k14.Streams62
open SixInputPrefix MorningSuffix SixInputCompact

def Span (test : Nat → Bool) (lo n : Nat) := ∀ i : Fin n, test (lo+i.val)=true

theorem spanAppend {test l a b} (h : Span test l a) (q : Span test (l+a) b) : Span test l (a+b) := by
  intro i
  by_cases left : i.val < a
  · exact h ⟨i.val,left⟩
  · have lt := i.isLt
    have ok := q ⟨i.val-a,by omega⟩
    change test (l+a+(i.val-a))=true at ok
    simpa only [show l+a+(i.val-a)=l+i.val by omega] using ok

def verifyPiece (books : Array ANSBook) (bank next : Nat → Option State) (seek : State → Nat)
    (chunk : Nat → List Nat) (n stride j : Nat) : Bool :=
  blockStream books bank next seek (j*stride) (min stride (n-j*stride)) (joinWords (chunk j))

theorem allPieces {books bank next seek data n stride ct}
    (nonzero : 0<stride) (cover : n ≤ ct*stride)
    (stop : ∀ (i : Nat), n ≤ i → bank i = none)
    (later : ∀ (i : Nat) (s : State), next i = some s → ¬ Possible full target s)
    (all : Span (verifyPiece books bank next seek data n stride) 0 ct) :
    ∀ i s, bank i = some s → ¬Possible full target s := by
  intro i s found
  by_cases hi : i<n
  · let j := i/stride
    have jb : j<ct := (Nat.div_lt_iff_lt_mul nonzero).mpr (hi.trans_le cover)
    have yes := all ⟨j,jb⟩
    simp only [Nat.zero_add,Fin.val_mk] at yes
    change blockStream books bank next seek (j*stride) (min stride (n-j*stride)) (joinWords (data j)) = true at yes
    have low : j*stride ≤ i := Nat.div_mul_le_self i stride
    have rem : i%stride < stride := Nat.mod_lt _ nonzero
    have sum : i%stride+j*stride=i := Nat.mod_add_div' i stride
    have bound : i<j*stride+min stride (n-j*stride) := by omega
    exact blockStream_ok later yes i low bound s found
  · rw [stop i (by omega)] at found
    contradiction

end PEqualNP.Outside.V_meta_127462__k14.Streams62
namespace PEqualNP.Outside.V_meta_127462__k14.Streams62
open SixInputPrefix MorningSuffix SixInputCompact Compact62
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T1a := pageWord #[#[2013267730,3116663951,5283267526,9594061534,18196021800,354107877,93618628,637895087,69767086350,917815530,138494820584,35419406473,1196130399,26296402013,43477794897,77838860368,52070367285,155150450740,86431825960,22007971865,1741504534,1473429525,103613464597,275949371408,19862208527,18788712462,37042552845,10199220235,146564612107,2012299272,3757260807,172334841863,13421166597,11273764868,35969892356,39191183364,70329761796,73551052804,5905383427,71403683843,6979223554,139049500673,140123258881,142270758913,206695284737]]
def T1j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,8,8,9,9,10,10,11,12,14,15,18,23] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T2a := pageWord #[#[4160750673,18105374,303809194,20313424391,10658251198,7444332976,606306688,6383960428,11758633322,19280757093,22507831531,902627517,39694647430,37549359233,70837469311,43996004476,1182580856,71917289572,74066411612,78362886236,13939884113,86955655244,36491034693,142792605765,112192094263,1463369781,140648022065,147091275820,139575803945,155682603049,23076159528,27371782183,223867174948,30594236450,26836697121,44553977884,24153341980,47776120858,28449194008,82136678423,172868239382,1740996630,45630554127,56368218126,14492516365,120793169932,52610760716,60664021003],#[215283023882,95024103434,2011381769,54222225417,40263729160,90729725960,41337733127,88582488071,15568158726,79992766470,20937064453,53149401093,107910316036,75698126852,87509352452,2281160707,78919532547,163745185795,12347637763,104152612867,104689532930,105763307522,150860496898,38117638145,174482866177,210990104577,74624909313,159450529793,173409189889,180925399041,241054957569,148713177089,157303128065,207769010177,208842768385]]
def T2j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,4,4,4,5,5,5,5,6,6,6,7,7,8,8,8,9,9,9,10,10,11,12,13,14,15,16,17,18,19,21,23,25,28,31,35,40,48] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T3a := pageWord #[#[1897,12781765645,316507097,601080337,24634720679,89066160357,21424177376,892535000,23578869959,88006639793,46133608624,72980037775,45065093261,8560181382,91240497269,16080486499,80506617947,79434367061,48297246799,38634864713,76217024584,15014920258,41859547202,113264459840,1193705531,116487700539,40789868594,75150426153,25222103078,28980822052,114343886880,32740032543,31129927706,82669961241,56900567062,95555633174,157833019412,175013216275,1470005266,48849158162,112737091600,42407264270,106295132174,108442845198,108979945486,177162780686,54756442125,89653264396],#[27913306123,46703968267,49925373963,57441746955,16639737866,58515832842,92875735050,31672614921,53684469768,110056046600,156763947016,97171406855,122941325319,149248114695,159985647623,224947142663,106835656710,129384333318,144953688070,64960020486,96098631686,141732757510,148175306758,61202317317,76771655684,84287913988,173945421828,232464416772,29527277571,91804352515,143880880131,226022178819,62813470722,216358584322,228169777154,1744502786,55297409026,81067245570,121332596738,125090725890,151397433346,213137620994,217432621058,219580137474,99321085953,212063993857]]
def T3j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3,4,4,4,4,5,6,6,7,7,8,9,9,10,11,12,13,14,15,16,18,19,21,23,25,28,32,38,46,60] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T4a := pageWord #[#[4324,339281218,47203320347,638599569,81578459337,90171687108,93396123829,92325347455,925155421,49379278941,118637150281,42939547712,50456789051,25761693745,59048493100,111125692460,77303545895,55829348381,30060019736,50998378520,57978093592,97706934296,114887196696,84822818836,96634306580,59590541327,99856105487,110593769487,117036466191,117573582863,1207058442,63350030346,83751288842,85362065418,17179623429,67108700165,101468520453]]
def T4j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,4,4,5,6,6,7,9,10,12,15,19,25] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T5a := pageWord #[#[6020,367068625,659898927,937492604]]
def T5j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T6a := pageWord #[#[7168,385876992]]
def T6j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T9a := pageWord #[#[3087008805,151602141,12109815077700219,5278483022,2066924096,9592553963,339575216,78217598,621347167,18209620301,8164566629613880,11304972633375018,13240113103143207,915816651,10474438714261697,35416260766,7606215536328835,69780734056,138501914728,1198882903,10729739099258967,8455038521376832,8164578474131512,1472135208,52072874016,26303594524,86433595415,275949404179,18788548623,1743142927,103614644238,43485331465,6978256905,10199629830,11273469957,3757359109,2012610565,35969777669,70329597956,172335136772,5905219588,22011412484,77846052867,71403651074,37043945474,155155578882,2281619457,39191511041],#[13421723649,73551282177,206695284737]]
def T9j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4,5,5,5,6,6,6,6,7,7,7,8,8,8,9,9,10,10,10,11,11,12,12,13,13,14,15,15,16,18,19,20,23,27] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T10a := pageWord #[#[134219151,13240113020781212,12109815078371986,11304972577620608,8164566589456879,63635922,339706302,7460553026,10474438684279099,625885455,20360331482,4257775829,7606215517257912,8455038496915616,11783094425,8164578453749910,916422787,10716463217,10729739087806576,22531309679,6427000939,13944946777,39716208727,37570150460,44013584434,1198948401,86964879396,19319734307,71933657122,74081697825,70861013020,140654690329,142802583576,78378467349,1472053267,45629997074,147098894353,26840088592,155689369616,172869500943,36504535054,88581242892,47779250185,30599528457,14493548552,60664578055,90729463816,139584847879],#[27378941958,95024775174,1743552517,54222766085,23084335108,79992717316,12347047940,28453240835,15568388099,44559466499,82140479491,112205299715,120795283459,284540960771,52612775938,56370905090,104689319938,310310912002,278098690050,293131108354,2012889089,24158830593,105763225601,2281373697,40265007105,75698503681,280246337537,87509696513,107910807553,157302947841,223874957313,20937768961,53150040065,159450497025,78919876609,104152825857,163745513473,8052965377,180925415425,38117769217,41339011073,176630497281,189515415553]]
def T10j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,5,5,5,6,6,6,6,7,7,8,8,8,9,9,10,10,11,12,12,13,14,15,16,16,18,19,20,21,23,25,29,34,43] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T11a := pageWord #[#[134219445,13240113025598583,11304972579439419,8164566594339537,72221234,10474438681854428,12109815133340085,8455038489772389,8164578447327574,376275241,7606215529447607,24677548202,655360139,10729739093459063,12873400421,929677390,89112002603,15024521254,1200717859,48311713825,91261927451,21469151257,46165622807,49924096016,41871294480,73010069520,177163288591,23618453517,1472741389,16639557645,8586706956,45094125580,88043995147,157837393931,79454421002,175017607178,28988882953,76233670664,40800321543,38652952583,144953507846,27915747333,75160469509,80529260549,1743536133,84287520773,95561891845,181461319685],#[31674417156,159986630660,31137677316,16105357316,25232228356,116500348931,151397007363,42412261378,97173127170,32748650498,82677678082,92878258178,99320741890,141733576706,48854941697,54760538113,149249835009,156766044161,2281455617,61739925505,114353291265,148176175105,2013085697,46707605505,58518781953,64961249281,110058422273,112742793217,190052220929,56908251137,106300391425,168040562689,232465088513]]
def T11j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,7,7,7,8,8,8,9,9,10,10,11,12,13,14,16,19,25,36] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T12a := pageWord #[#[134219730,13240113030268238,8164566588982186,11304972602999633,8455038477714028,8164578439578219,10474438705054259,113852744,12109815163338972,391266495,10729739098652796,7606215544733813,666779722,93412442143,81601789977,937345046,47242821654,90192855055,49390911501,1206960135,1475510279,25769033735,92341141510,97709948934,96636305412,162134622212,179314556932,183609589764,185757138948,42949541891,99857907715,50465832961,83751845889]]
def T12j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,5,5,5,5,6,6,6,6,6,7,7,8,8,9,9,10,12,15] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T13a := pageWord #[#[134219548,13240113027286231,8164566584050751,11304972600509314,8164578427732828,8455038490116918,10474438710625002,122421589,12109815172120740,7606215547437144,400572466,10729739105648691,670662669,939311117]]
def T13j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,4,4,5,5,5,5,5,5,6,6,6,6,6,6,7,7,7,8,9] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T14a := pageWord #[#[134220155,13240113037231597,8164566598550718,8164578429600502,8455038490313462,11304972641927775,10474438719717679,392691864,7606215543488664,10729739101929624,12109815175839896]]
def T14j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5,5,6,6,6,7,8,9,10] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T15a := pageWord #[#[8164566533932374,8164578367472982,8455038438147413,10474438667552085,11304972622071125,13240113109321045]]
def T15j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T16a := pageWord #[#[268439668,203229367,105563573,532152605,671039491]]
def T16j (i : Nat) : Nat := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,3] : Array Nat)[i]?.getD 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def T17a := pageWord #[#[671089349,4440801929,424903269,2313994776,1249034669,8772256060,992805124,17371627762,1806336238,5031461086,5571969239,2891137231,34569912487,2628829342,21690335371,10820976775,4783390820,10959044701,3175940186,19417759827,17942724688,6132875339,28011593801,5464211526,9357672515,18485575746,21573664831,1576255550,9898770493,3457318970,17685348409,11378049080,5741822004,6547980339,11917525041,12992069681,19569541163,22254600233,6014926888,4673404968,9103245348,10043359267,35142647843,10312941602,11521458209,22796288029,35681665053,9778118683],#[14341963803,11121180698,11255824410,19711967257,21994078232,14075625496,36758814744,6828654615,12466176023,43202412566,7635075094,3608903701,15151972373,28305653781,2536194069,5355110420,10589929491,8979628051,14617083922,19986087954,6296174609,18376048657,18242109457,20524089361,9250078736,9652994064,3076587535,19854049295,26967834639,34886926351,22136487950,55959584782,2138505230,3346694158,4018012174,7105249293,18648186893,38915276813,4153098253,20125220876,22675554316,28581330956,12072747020,21870837772,29118791692,6704627723,13549912075,38783025163],#[5899862027,11805622283,23751180299,25898844171,5229494282,18919866378,27241529354,10464477193,17578164233,30194778121,26168393736,4962123784,12210012167,13283868679,9525886983,10197090311,11673600007,14894940166,19055788038,27511603206,36638507014,68985077766,3889577990,53818671110,8184741893,16237887493,7916470277,13822132229,26036027397,17848827908,18788417540,23351885828,7782694916,12748816388,13151535108,26439155716,3756425219,13688586243,14225506307,15701950467,18117918723,21070757891,22412984323,22949904387,23218388995,6441222147,12346851331,12615335939],#[20400013315,22547546115,26708344834,27111030786,44290932738,10736533506,14763098114,16776396802,20668743682,24024219650,30735138818,32345784322,43754323970,7247134722,19192545282,20266319874,20803223554,31272239106,36238327810,39459586050,43083497474,939163649,1476050945,2012938241,16508469249,23085154305,23890477057,24293146625,24830033921,26574880769,39996669953,52747370497,1744650241,2818408449,4294819841,8052932609,8455602177,16374464513,27782987777,28185657345,29662068737,37849366529,45365575681]]
def T17j (i : Nat) : Nat := (#[0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,5,5,5,6,6,7,7,8,8,9,10,10,11,11,12,13,14,15,16,17,18,20,22,23,25,27,29,32,34,37,40,44,49,54,59,66,73,82,92,105,125] : Array Nat)[i]?.getD 0
def books : Array ANSBook := #[(fun _ => 0,fun _ => 0),(T1a,T1j),(T2a,T2j),(T3a,T3j),(T4a,T4j),(T5a,T5j),(T6a,T6j),(fun _ => 0,fun _ => 0),(fun _ => 0,fun _ => 0),(T9a,T9j),(T10a,T10j),(T11a,T11j),(T12a,T12j),(T13a,T13j),(T14a,T14j),(T15a,T15j),(T16a,T16j),(T17a,T17j)]
def G13bank (i : Nat) : Option State := if i < 3 then let u := (#[2,3,4] : Array Nat)[i]?.getD 0; some (rootState (13-u) u) else none
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G13O := pageWord #[#[12]]
def G13seek := bucketStart G13O 1 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G13C0 : Array (List Nat) := #[[1132555551242787391,805063716550461499,754591619127710399,365184969903076864,873216209401014703,39736370276]]
def G13chunk := chunkAt #[G13C0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G12P := pageWord #[#[363761610951560327,111520212091150651,130043920979855659,706083375658945599,134268051208408411,116072547203734867,163333714231045259,431504868746091647,125017776261172881,288269253431531018,56578131677937955,633172744193830401,453855468124712454]]
def G12bank := ptrBank G13bank G12P 10 8 78
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G12O := pageWord #[#[371054837426667904,762455589350041793,1134193427813387286,1382853367857921]]
def G12seek := bucketStart G12O 32 7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G12C0 : Array (List Nat) := #[[96011403302904287,1058498475163059045,745374559726192468,291304643385581767,312647520779252154,392169073198816300,349711976776998648,1088378694019182290,709806158314438785,316162527640932034,563007927932997325,844872390643440605,417302474033041910,10381184916842954,233103396692348715,723551546287379214,617676224391624971,757304621346021840,784888102383246101,1134896225516073070,65823237],[753864023918441035,1007379158042902794,488126210368301141,770334820126329102,767472477720244844,426535091971751865,325170040169130610,778929823779331222,1094292100126088385,977094484237238838,185491586897138677,649153455343420009,334724547867528151,610815874894211958,793759834786537983,77277343513343891,96033272402068270,517615565917492102,645483896881412223,17070805745660165,201694209568222412,66811380662444112,574554345491195684,352200354801278545,1053600294380327956,4598292],[862637398368340490,1125786552535597042,301815427323110986,973589820698940964,744669847176400933,839711079664992182,304207245906602898,25105501182568450,157008981012997217,1060846925895963228,758078821199186424,1115037087666002766,699168338972532048,657288992652985978,287916280907593269,398636953049456277,765552189010266447,625398655797522704,51401211024257905,266076808327811773,250949828259104830,488432768749615187,224163495092869145,399245771460430974,14574095495],[691020008687513496,300029147336209334,153352588827246416,446631029289623352,410992795842881835,953794305818359981,669524361120448175,1141548404681828031,383486845953714386,1100450710581213260,149788287104166167,706084390461864032,91319421581856655,213087813852487460,471877660809237788,304124302678160563,623283083680133203,1021798789245369941,965069337032780410,835952312143302489,3094],[1133315050588423092,447962057052263754,848518129892886528,703732746626278200,1108792193955045935,259933022198247665,464667911547204341,944159717601883214,985003239540363094,160585067812638986,1046333658679759191,833272031418058490,27062907647271274,962348911228629816,87982449589737013,1124946655616901424,856589399652977375,1047105255225621172,762018557779956263,140050053825368626,998496998346309348,285376],[123932443787506309,42189419895173202,10249514371233861,532597736017448594,623982671464337180,557926594636345761,1141707645974944071,132131577356643368,1073317597866304383,350785872069035887,1076173653093747191,194907832335509031,748780150562666332,495765783604400830,1149111351122230934,412957043487976149,687990071051992190,1098367040652683883,841361205380938586,6933438091092567,696367032893775014,239284181047437135,677853127],[292451799622822770,409225458867491299,723287833694915965,876091013993523074,738620021130059751,477114061597844830,1038728464178685341,267284047778505346,851189175693552347,647309836745351124,766574915684762103,348598019632419610,607313550961522481,1105580539453687432,278699191737011427,730942453133463218,212075259630448096,940268896073019252,780863170882293484,678016293152881845,297893396945564664,924383478373854575,1077475582398809814,1379905],[1008686212060184961,952333809732633524,722954841284556442,987682234584283207,828528688680116139,244367830528077286,207704283020382817,1014319196845962725,956160159153444082,50308769822809371,151881404444157319,1009699113495105324,488596895695318093,601251182855459705,381051534663370165,335946563953355282,281120070014356149,55],[899805997359746230,699261112791967006,166365986721407559,849897478520264148,276205865641190002,804489717770533316,494122482003605999,379371495580722884,340223330761030152,230601959249819816,95173923346616692,91915801022503852,721617643640016816,196452951223382090,883317371343129590,774400924256151558,815841864398970804,11772500875698860],[203987433338997754,717496103402403270,751420391100220290,717460794979531842,905514957137176271,82518669188099463,509358724258364000,992279637985052022,886820097647158421,565160400292279377,479662076425544848,68150079911445251,106791734958015077,300753238659757698,1112091771884605480,28000262764440]]
def G12chunk := chunkAt #[G12C0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11P := pageWord #[#[24888339277218599,623017769500523387,267243223935337767,496993054780101247,198618623123888706,14614011887951705,167883751216988675,15307881412538632,166744723389097101,31008623970990761,203731923009126759,301180801110623607,159540299400584119,136273924712368741,630935112104655011,345905318130302539,94611261327654563,465529924684450415,562433252218160431,330947823863541291,581780885523350673,409806755248046995,616413627021889923,88072818570985665,519607137646512577,446816406749649790,14752054153420731,247113996457453835,349072413117491834,549596389166552462,365601461479977575,415543801908414323,248138148704923143,246785715041579671,168659793914857883,361490178030602619,23900845665790017,282296961741984143,167177764625691551,420434438218943417,121008572726809191,31647518415428759,454692050853932703,594559718170765703,474960724047967023,466171978408857606,108318004685911489,536532197410046559],#[562081755269532222,590798591673837101,87099874654272383,668015010588958728,3426947228344993,121285901599160138,475249419787410555,255691033327286947,525637547567658075,525002297111587995,462723871563683009,415818731396085147,29631133352308263,420913167233396746,111922436277646193,588678537794557099,635360288362576557,529215774239476891,262725910234775903,140846683125842291,578240244522233418,95672915958534019,473551264666595011,311717374176865875,525988300710253115,402617636235840151,416737914443567768,204574596100363417,362656356049661601,589657822604568145,168569043430623574,22347191051726594,194203728120366219,141411069541590650,83531315117524155,380642409718186439,347553633847052981,45336209301484325,343580259114929054,355029163925254691,366886203366817347,529150074150561433,463006471938883697,11488254206459510,387601370192906675,75402483451922585,382545123689997580,31494028201987942],#[582622816313124975,20516772472733221,121991238376032113,365970421383401919,410374155936579919,681385660112092729,256969159602061413,475108052271608451,607894812905256059,470347625441076379,177016824889180535,536751399659343163,672479860809024382,346847998618617215,366315625159626681,365479745300499747,317031740851991114,565277193836659393,72071958036389787,158238965853556095,331000414684483967,379552946634985891,24677013194652227,581859998058778458,451881584863002697,534361134343620914,475179452632477353,144409411700068971,680820492029528630,121435062469502111,129180402971820359,564442886477712325,15803421807970345,96652757717131840,365192781036227078,534630040046058311,626108537786962327,85899448367034975,348857277900693282,92161741475391883,579892469253126835,166141748951920327,29949639191530179,554552470179136595,577770398555416739,186667466583812471,623434534276870775,453582135637513395],#[119454672962397083,495718589744557723,474690094781737075,329372520776279203,24183415818525807,523734772172753674,354460050041571409,601283540639628579,41910831541890625,120031879981410687,582552884409044996,560046424779661435,168713886571606627,192894552328995639,163662755782170257,185508779743875696,257313409709972161,482995675754171053,420211158824501315,561309139785597083,158312014035141747,168995606697581439,535630760948829989,608390227489307841,23126657709225274,691074407573523355,140653037933937202,373345108313311839,544002745373829275,93498709790500995,129947561553280603,136910570953619363,159566135539682197,624562920507685535,681947667543572659,330113261318111557,165617011064934057,54327611512308855,159713267363924383,427577591693282675,157991929299119781,549829054981706873,612666423673458727,648908028146681025,195466850105068225,253870403126792897,564163371144420275,354202541088349263],#[87293614060320669,581987382081258331,473846698392634747,472334084082844554,354170898973244673,157284197308666507,460743067017446191,15664620209771786,118904007414524023,83569080289692359,168301217783520383,622731851488150607,365323472903421618,86800480680591445,578361639781118907,366008108118717512,626389948359227239,608514620676950967,67386875515217421,257373819801059723,535348917815724812,254561847814100129,159280401448520883,166893705026900603,330136898213753691,345626707955658299,657819758536213834,90332663777935763,286031691678819003,74671065762595159,367081906681627289,159015432989427019,246376573893200283,473703487180971139,528444163763714727,588120262743304312,577850570523909195,465386357890075047,51827549864795137,14052689654788362,374344533926253255,549723208081850888,589243004860451456,364598402748945675,19367]]
def G11bank := ptrBank G12bank G11P 15 8 945
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11O := pageWord #[#[7887901790570496,14649904750141448,36059610209077262,52969021031619620,60855825461199921,77760827487217721,83396934839113798,90160039460942923,105938044214923346,113824848644506720,126220752409176169,141999855602095219,155522766309821569,164538769181127820,181443775504212118,187080980220251297,203985985467495594,220886593743022263,238921896945718469,253572907656240340,267095815138543841,279496121250991343,296398925325396217,306540830256276744,321191838816163090,330210043938245921,338099047390029096,350494951152598316,362891956579523895,375287860345247044,383180166633179472,397828971870643543,409097875144151396,418116079188293996,435019988147233142,447418094160585092,458686998506782094,474465004338706843,484608009852855719,500388217929259441,515037021022388670,525181127122956746,544336831598515669,555609040929399271,568004942545534445,580404149144252922,596181056536191492,604071163798770195],#[619849168555899420,629992171921516073,642389179495926322,650277082363393595,659294184745274946,669437191333163594,675073293313200724,688592899035198042,698738102498859620,711136210661790317,729168217477085820,741566321339804298,759596129132897944,768613233667512997,776502236045553323,793406143931799220,801294046798217920,819326055766243017,831725261288074969,846376268775269095,861027275186623218,868917380302766847,882441384073371396,891455187920371471,904979192764723994,916250296134179619,925266301156115246,941041006301471544,957944914189820741,969217122445911895,982741125138579293,996265134277898088,1007537339311710070,1022188340353305471,1034582049392836492,1045853154910823320,1060504159173642144,991872942]]
def G11seek := bucketStart G11O 512 10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11C0 : Array (List Nat) := #[[270874468225419542,451414317651614827,505322154353070925,990946938783123436,532609158216711081,766449470074259595,435839383927660964,635141514072940603,79254781042530560,545507068972667269,74347772704569713,239007997278937138,6],[707089045156692678,65697680144613634,885530003194389589,1118074535614139117,448536407173106171,786273491574780624,965267956263198857,1098877157957913838,168452817062334881,1135697014271536853,293852184151084605,839089587890069994,539437231703365325,923459624799478434,253253922667752567,190122287771587229,608840418218011632,2666],[1125778567998636304,502026592232835926,981532450441142993,870926038999407987,942000413175793832,326206191725738677,380763475038330333,884316150071244445,825645818486388849,940239692701300698,358436526217748894,857422382354973401,560089762140419545,303777849173714661,399852623542426324,563169518580766307,636895562012146695,578688752103931629,96771691],[455913825300450729,908509312051246335,224313512536347474,97990129370767060,896867150736535426,117165179059531196,673194366925716027,935958427596530146,207393144964110854,1000120927449830572,704756004212464943,774937861513235533,574397913710536329,104040515553967271,963934895893554412,184177712646837779,27],[202040386785255309,1072261038641566550,291747639710496406,42820244626722496,556641748818858804,264302697017568886,585414292042017244,580069505983754910,1079110870708874045,1036072479660448436,1010067709553780756,998007914319328844,677194646397095019,751400976340797216,252380087743042805,740946030277403172,734942958781183028,1122444636932515619,577060391002650829,5052],[206133088963680370,234377680203731924,664845455718659032,901440121800361178,439146749874348894,320984656659249480,391176136352842996,267438202695114319,1126108389820027963,624430043597617643,235276714510236283,37866848150054792,561134379407520200,548228309565132699,2],[801043900527980339,1014978290468985650,308768367042040662,571325848047707355,964364069729944523,302853278858394207,900103005062349632,628748892206211192,1071584601499102000,1127753384982368058,1038253001972379284,669432031770870220,208679557286083257,822214297853774940,1],[657090290099097018,1057754416727778394,214396513837950959,605542043183643563,484007132513539160,417775591967941102,703118831223472897,870182313686710604,571568804293173586,823852081740379677,982273708340177144,789073735212466624,48114187403],[821421194620339319,749221996066149119,395825768782018107,1120954738354470506,429652427765995864,675989306038417703,48048744310502012,411997630965385231,1111764336437936053,1008377286433718909,497335019139349300,1123273827025988807,516188454511558523,464387239404728759,463707446394475883,943918912898703306,259829273489869104,964767648096392729,822790262941887317,706172941391830552,493976632774708294,150612961970327],[1067414160932192522,82695717615583769,219396018353753394,148032881508717569,425695338674571948,981686376390298094,445404394208375967,232241208257606408,369036260936190060,102165765919112477,419410744704592011,711421243656072233,840198826845696103,908931895876333676,41832989613],[619055373988302028,25581918154769570,41631373315764588,280922776945081815,703581401252587899,352125087837919409,138136018822034469,817701953037595127,14834143846461508,1074354389196179757,1009215287303926,300252633176880689,412318657901023059,1711242585927738],[1070245799530998643,489924104485600577,572078647831023217,295505031304798881,421172358511904117,730472403092151569,486923560978081734,79689540045667770,24929625775043355,667915632511094876,611806550197792592,869965746691247431,637675059637502793,205465812954997718,715896299960138471,1017873722959063796,3033772920],[547328817711060429,272795775801457957,193575979795646226,722153704265278056,412030781933759002,457671472905037462,650063251733380894,572904036647600016,116459858603606698,460449699498556120,889081206123900771,284384102237563290,868913744549346059,806956603653091437,574417472710861271,450133875731486910,227390869235873145,2434],[1116439673543647932,91843375582548265,189904927221901165,441760767623153052,1051249352021165432,914039799991159927,232751439673170442,430102284885992608,613558155088040731,250586053835698286,69660275148514908,1004519567826754618,860817875983477703,843382687224485515,553617281866484625,278146021965054022,567289027262377659,436320925146112567,876526194002127875,3444101],[521715042872896549,822683469456049190,1083840677923441679,449588699440617378,946384917494148399,88752296904603684,491228367078601428,85465073121724856,700991001196660556,664224719873320064,225154088745915771,627372175580753971,634549973305759319,149819983602424977,225302407911370974,1131655],[217207651842023235,382175872419351225,1152025864849160669,670552882065566402,154637003663704969,476465316026563654,372314262992727591,1143027969684024732,807939719371868814,86323484703257761,305639512573777168,1079884303938882604,147059579449958675,631256983512024057,388670148630662],[299003302419264663,966577557005867685,286721492391440170,707902920478304096,712607493625452794,348985982968373643,922461489225059476,933357059890171416,882857459845260198,520133405083404083,177757400044351910,285983391468261948,1056149178875025537,418679129298085748,902209902615774244,265591682938343907,883074826617467593,510966201482868566,152755535962904061,380772267258800622],[542460338799530679,36480495855001984,1095593041403080788,944530637038072451,118083213083421884,454304046253262809,956622845675268725,1010952414843959434,814682936858993981,1004928193506958682,845574282333763550,960156542737706855,1095240304521155548,834166202104018952,475181187326285586,3897475620049],[47055263054651418,554105691158746261,805211881765693920,1131599671830898473,757592233323897232,894928339583769814,340822571780478315,9823799508489755,682526638652326846,639399808927602180,441674924154619148,382178365122917594,934010430837864508,211],[717977265447408987,444212452265513433,82497476261219687,359599484607291097,1025922055412465536,537665325087988845,609230969516587419,806559195396437775,503502374413936579,848682417282050739,585142264978427715,733538247243101745,351677966837574134,97873425724497170,423741720013086902,3636196],[882753776678520459,132010688526284548,828088274963174743,734388906921544377,209636294363109335,56964190947756058,511829576696093781,257857768508688391,93234443091172387,400085818923816250,1080965545937820834,640541193784065041,723641803567663121,28904119442372],[905712389719802455,751168640443243578,352322678140785350,541169429477495132,933244960768806561,781219163426577051,1112423640118672418,1058125611819544522,885935691251083738,242981508830155124,41605739179271566,137244978539686559,297481953322607950,522142894891205811],[279745592769353496,16328440065782207,363085466106892826,216626417686060712,765966061349701064,13688747670621997,319398645331988078,223656341816353999,565262411305783435,92447155087615696,418115879504029507,224233804454565172,654257384652403408,659065420708881531,568186896410398768,669409106193268916,215398544979680338,611707529035757664,390395717616752501,976378117303556577,260253378751963586,952243972680634276,608163490728905609,213983],[749372525963146467,792933928615334378,863353761629094238,754079496140056654,955957866432619313,479365158904269618,524469132152955571,746752482905850292,1043642238723365921,1077096256250319269,796715732625144603,1024154091439117175,1054646273803670862,475597611561280768,792219382369958232,2254781884]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11C1 : Array (List Nat) := #[[669726167282861102,518027682166094631,173282542760177688,509329067866782489,165771743527891151,261232921591792946,161659163187382498,28070616407965211,922763377598533636,495672883328859981,1018595638543839691,349291498255562631,667448458487114594,763759110679085733,39193139225725845,521463290203027830,475978625453051255,872147132254537198,563953324242298567,5187],[260012019664170481,718906460371333748,908653108147403443,9472591673334766,27881345526393494,483857331258293201,1045784044777504248,320684063762773999,167463870474027226,682760469953035549,1018304376202336484,919874404533777191,577526013378712643,813968489407756020,20556553844537811],[1108997898151529211,800999979699304317,569176870171160430,104885569799843739,938017735704727149,17087231810748447,29250324963344110,281834947156051485,738981460077626416,207418130692450634,453146649688949527,105509264161006992,700965594253229032,476108255372320104,459980661558496279,345761082043453674,614474206282942802,58279],[999488605229719503,712318644174980392,540252786272230148,226456341325192369,722473604696216637,593081304677948029,268044746071143797,205623737209305736,406670252378514600,1050899589409236057,775740690409170662,946265080276921275,295929598203859748,165656823878046844,412324832501453191,936344300088704898,648796881696016519,108573906016185099,12315988008226],[221311660858797085,87880727512117810,728605256613653191,11722146209074142,1044133366041879761,309725126684840300,248068099072005032,225294696937783350,707560745302412952,1063950041051831154,494046876127419294,772796072668725254,519681635174],[842511190552380234,987736574591522167,446789947602932148,51797918122448476,730633487190649229,38077318726412242,930006015340136530,223449806274397590,550916213405666389,314607682565583837,115331028290637438,245194045206276206,937404284836000579,78629633635026411,519999789438200463,467331673544933757,395089999611751643,1088855466079148120,572957898136071222,1123796681639359027,362889292067294795,55563172160872052,302336382743403492,485524040687146102,297574480606502135,555262818378028],[685444760333143309,196818248837245578,893863685576096757,1044289278490088466,122161510266172287,946251391873502677,585532969932101453,1123973161451169332,834756025567233541,23412146578399590,85464120033670673,837822023694209543,850180013047514084,996032929421504575,266234147802761347,574895892937986264,3277471593],[674023939672995543,273386466004565106,139209229911424025,812175344948403238,955821432870591397,868428280318265113,583313053550446905,313000644783454745,363156836604106546,782921306947022624,355719484703469293,888700504115814094,304679020184784582,961096422997892621,783722263137654930,333279626981175680,523303038053146522,1672],[353617417551052742,1069590471331377024,750954060469421197,464614692635551090,1007220075028941187,733846322361492107,427193389201455289,642038489457270863,721707345011653308,86024115396172032,456289559469919741,901551595607678318,915606649266385802,95191823316425092,85740504],[741612894824762424,1096062167632338235,39611573239550002,540175741105206494,48613179678801247,911705472560255890,541897645160467861,642599428102290541,1087593898981478557,341150432996370765,1109205954651702380,614233453786607312,470882763396976532,671062342725108557,17476997381377],[473589708180850765,958731765369285623,874025868407688479,593987725453314553,215782607881288579,266492585258220776,987117271285979435,357632542577266021,893726637467408639,430860473837719097,995808597388420495,161066065573528900,911381016237394698,788867106518563179,407149159014939743,1026189198955925459,65694372672763],[130872242747151366,167395209903250637,944622798533167368,609776639994857537,474812964500058102,631491262875220211,224909329388056933,189221232477608845,370160634470060818,766243316112483315,767910030074953910,804601530041568129,441801301719558178,17479867352],[672155878192870538,1074093668251116299,368130730605865780,768932162496191999,900129921016994351,72239835569923952,339693941522460207,932690161397098054,262027479739737780,353643142370913,931857033022362705,853078052299574856,183707461719521252,1040071686630785843,820634102668481821,1011874821554850432,255477176127657908,95778873985453568,603528428611827199,490560226114414956,371334773083638674,18522737183],[581966675392413528,783890311741890062,1008762449784716135,175973844337749303,633593520214301101,750266261752987840,500523854121170606,921401525448509356,543434347799050686,552061820025377672,701219479114080329,1117550908834411547,694194085287127517,767051462408216765,44777329675389517,943116768582366481,1135627570003514974,627535015791727590],[499702862095795524,660644009026089107,384934655841470164,349734158398036535,487105942913887155,644405020114005204,1073307819433225063,973674006431937299,1043551364839200104,14700366385701120,514955744282389432,902124601456258844,137464583095268629,163819732310902767,156448699831977677,940168423731094868,578636470108722475,170480851820618983,4665],[692449580227777243,402662163166007491,187095868869231503,331417428088532210,37320964387293634,172585432795632351,546815120999402460,252285889000924399,668863583219290254,833189015873150457,915983630727074036,592872145622055502,94869526258406152,597205713192887944,65947157629737946,182639821269068304,309153417998],[1093346665098281708,1134475327435591613,967420807569086420,199477630853768353,204209833274373217,692946219086199837,683366989803433190,939832117964421885,326155669333307839,446371708041512248,1117443558850051484,830643632414313160,1039445279381682841,630766019558496542,742035934794570878,262551117008186316,661118002020659818,7586],[868974191811528137,472850065954300820,671397535163814988,781884608057715382,466677032913399105,201748112648600841,544545396669549486,227430159599297207,267449897456469462,657976391358759049,430135041915685385,281491812886475291,660502657236674769,622900392935647488,446364709303848207,127065088377501882,922042017906874419,514842851549278909,1041594755257624551,8360749171260],[249257969323600451,619156297903773851,49976492529951510,142260438842766752,977154173108888282,344006701225780480,848337072235814931,974659469433566456,313289488914804697,163383716708098661,313515476088809141,762948577507229110,1039214112381158785,334108755830438922,599201107980375811,507011733854125358,930],[804199468693320186,491911049032721129,568726437473976539,849514877921919449,1140646324753001270,1127617575989370108,184860999446648355,589077944227648607,1126097183858744087,149129451485702466,29256037257348323,1008448768250126266,628308025920427003,1098723661749245126,284913552246019002,359283125481160648,9363203],[284027309570881308,706033207833664053,555453086824246689,45690358684349404,46403177717986668,605025371404636378,900010022713074703,369708690081107235,85938577006989361,69930544439775348,82268627984683796,556364692158718150,458099573999643781,505303912308476003,140349142575963726,91359464],[950721075000337368,726390116598147588,164758756407939206,79818791499100972,827974728753038682,333140278372267084,767820967259493610,536216701762218915,978573545571019298,482213351150216837,713940766369037663,471025671051352782,22573258667227408,364942994897847604,898917714736499824,267104983781155155,680635152973162363,803077815887553825,451298130260108161,9720396109251726,137060362946805858,806256217345061840,38415],[1135601834215813474,49013586619881938,6951317900902657,12295744026883808,187133275714202045,30263818984843418,980871572436367420,163971352676774495,411634236939261447,151405894021698005,72453751886082629,1067303779815378296,57062665028055969,161699],[959561637864563608,659892577489494393,61801825371662863,9154929827729308,345886778173591158,371895942229645125,973546862827024024,71790735411358941,894854479539506635,116828674720760797,647282792954192954,511089890103955903,93724056169900298,711542792006411445,1035394611977133037,522909741993257453,226582393761683765,231032132714177343,645472500081855462,4862033230]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11C2 : Array (List Nat) := #[[627812460095357268,735050404770523498,745060185527976793,723536326435822291,322536752639927431,549221074845284744,128615111790615472,458682284411635681,1102431403909858523,818096725137338057,580517349532076539,43114847917904830,641748151741589068,711839657987243227,578604253271235563,85524708991197818],[951197141781450092,101488405032075152,310979448356142166,297213939221815248,245467057497486753,870447758188615679,666404849107839701,64699165672808987,959112984668719619,829820458325503352,491993757248983443,1006841955908689,4804750],[111458617048068326,199790653917610543,1059473119623505356,847307078791816110,85048898000909388,757608501741823323,372350693343635672,959407685619976348,46770044847942044,810337826701491602,459431673230581189,823820431711099226,471984710097254384,860673613973696384,1138179540691499770,25593991981188378,1118426396145589007,1054652599958838571,100946178],[688352665084806681,1110774989419053725,355726697321196341,625916378421839977,384481233158333470,1081248514322603601,769888353186313430,1000068339052865278,784041574804385890,1105360476811129073,339045861542039440,231584747631568772,965953176327565990,1],[926593449677132966,1023186758965015365,491120471513407442,1011339241113619620,1136749275604882855,852741853431219390,256400907332331818,625414120981558125,574877376574917325,14264312292622343,450439978782953380,770336878941085264,215364195968655784,828403727206825620],[235166588460310489,346087495138190536,203404508581647336,249355628737742726,843389902061925993,1052641124288646176,904859727036553241,214955498200686688,971830957384724715,428217280762573210,548319510520833686,418948087072165],[833963899537828740,193191512534479083,318019088762049945,688910955029614394,816685126498293571,923816897226886625,965254980523173778,655012349213078019,89530006773732524,498455133345602615,609084723524881482,434959836075674720,515923495625332756,1382419270],[883110394235546860,870379511049853362,869181578416963408,1072232801161149,588605182150413127,1071749610704179061,301317343017362018,490939161355272109,67305292878879003,204861298144199948,109007174943807169,453337916394335801,1122862091239284482,636006618557919959,19350402],[887764408371822743,440338400988664682,7775404462665166,1033295600087137857,860391332936144690,330372308812067303,819308637092519342,92164589627587918,591652426692143958,587256292506643974,1041474459444886023,952689327319027696,578940927467029334,832458394794207887,628959459076298682,1055612185045135109,91072645190051482,474150644222157120,915137],[329938109827654905,527126628550190813,25751882912779462,1148970725100331141,141851382589650591,51899004931905887,141036871417130446,841826667719331034,165000413999670648,922077355740891303,108234005984302591,394667603411657533,947618506839472380,790078060299792694,594668178286372274,1096601627036953811,15616],[710755553593655682,1132666785905680738,346143646993983768,1110321975180248782,24994574117051490,885553674307861472,494334607420896998,900370636429802228,998777107268703700,238619028646626371,423461870209502219,686154899855259646,579377852764763529,647170102],[495509336663209063,26424008226862834,270141024183924767,260151304664681175,868590546367184373,494120588993953199,245131120601902887,940935554501404217,742712956552930053,659952784357067558,1061954707719751425,601143433076722421,286596176161547558,724439667880888935,320485339786253067,1087263906305365879,40197413214642263,54],[993175053686216220,544091403010349715,248074253670547720,1061443446425968022,633476464863909488,121307882585808164,342511411592415287,195121819207625260,189409403494335338,81137262960094845,328095026834319195,103978061456888619,408715944912898340,105754151963360563,1096798012765916435,767779746870147682,97786120],[141657093035157023,416466909947600718,117964448685468940,488391391750908928,583048135911618456,616325647078313353,631288526377347028,737510153134318504,864998285371113446,526030541782901763,185798812678277989,925361895075126667,483348659198886138,1070089823089805922,1098881378583],[856616081894706962,904248973271968692,1085631992525373115,584544257572522225,718626805450495237,644991447179460503,579273835681825854,696988748812573831,866894887002979096,891073338541882963,357109097432105929,891436223145367758,1058941986408286012,47483515],[95689387705958236,806458508208798426,48997467598159962,917854058069672328,256264510804699529,144568559281209754,1121159566188158479,691826744309083603,1029314372445328832,579478385010164993,993167122193171873,397483017833599652,71161484806996197,514045487811800134,145071322458260735,2449118959141],[864186600023520492,454700090662160873,288890991908092101,66233774846987502,1056156902996420492,430001724934683615,244191216057502472,1144684584974008735,225254504682939834,359994055689982993,851452709988736460,105126462738497274,562598144761900843,646072355383704344,846902851049954808,718114333070516709,408014088963073573,883430479487418094,337130],[245863046224819909,282214693604589403,825530045777413454,848065570325096795,14627641993320627,566151042863259128,775144865732098360,1046128428094066849,693927009944835828,178550512585982278,715520345489035507,406138659240371572,514416611046887321,1114642121522492584,422351582693819761,15975235525729586,459359937280374723,1138362886894917956,1021862],[301751259322026694,464242257303640438,385925103782017340,167475878823264757,162822511007162557,546895574905373884,284058475377933674,762883494068233003,478477702031855377,246278691989589168,205353879020635016,1022409329879037855,984610642312871166,749386497804816528,235311063517420521,1106935931179183124,361646037922923588,616367345353764464,854949779913084006,230511676919113070,52776502077568352,54829605256540137,1057330375001542171,905],[1146162622891739910,577919021647685715,309827079529257547,130346651706749749,687042754361810567,934556170969370973,985088168235785074,745828367407603423,1124351578960145369,443881667714375963,406995879676178449,1002168032797863838,1099508008523968629,862776052154756652,873314575668168489,5214547587],[171956192755683523,54402756373716177,477167141220850587,403592176590785022,494703016752800384,45755609824849547,224075556359954979,527316976892179670,531583538009472437,556236476644814308,343297721242329212,1032149459778444981,89263435928203656,505349235907551174,302],[1015400042840305929,587766127868330657,308874132209444900,697642491123657550,1145025050060359189,1137750209689085585,127327617106166659,682809870807495010,608681134819125573,422426213081234135,1005133247534864963,718862852223815382,504061931935153220,1117649091850007579,8018442184692930,691606],[384594071953579994,907561714090183638,604043841216507781,846960312145579307,72689082255300661,57315738298598591,848946066281467774,196382798012134419,977681781245291540,723844636710001160,673945654523292767,988554614642836555,1023290530332557917,394133017298166788,805051288899991036,141143458245395575,702946826551392939,71775070056610499,8520013188336],[78745000259724824,110160816772724463,611182672973371950,405695074876498306,794587760481197302,1102815342290984299,1029757704504265884,29383366334061042,880169748290043485,854788936318660649,420236550770407032,1106077342392610554,1012265332369192687,12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11C3 : Array (List Nat) := #[[393634806261328052,98264573352522032,421079647803369323,915148674441531682,650485065409956469,460923401619683935,13321326636876109,75556451287488276,261360715999043765,1044892990814823135,611406258483492397,1082769252009973117,55791235307028818,497166533198088310,67080403319828918,820391994948460297,939909313941819439,888909600438649922,1151442567238709079,274224575919713714,36648597],[365100832514222280,453675103276506460,153889854263465489,1129559787790051750,892159769763620255,380994872043936370,396517141527821239,961450086123688087,217678347379713401,871389115596608893,852365200905224741,335170212317386151,248039839766390388,390202619077358973,207727967652],[1143256698266837479,79134903693850547,181431947375276487,2925726230569597,411725771350621675,1115025035551218858,498106534201451738,610140210092819526,1085353881686698925,78962015401496801,216681834243573836,892303556213701913,453999689806363213,593493357477865649,1869454877],[772437172234150360,295184407985765267,81999148859450791,984554611527946232,682373543269647348,1056082876557166959,15409646752464554,288029532898824756,469723090610410837,1096102747404249679,106400539708397078,611474376555126561,20627196721976409,440128347267871108,474789508760502639,7424049242],[1062070954589858268,791191785176961865,204867051386702600,284328874897122028,165496281137656384,458960607218026527,137028958040700808,49271223849995281,821675572675163658,464376438232751660,483453800040382214,1046087520025380104,472278442309427582,838913113331501816,141427963092457524,1002449277414613859,715257627619547377,763303891664861549,1844],[906947158371280169,893115382550980883,635088709426172303,233053238249208883,296697187659421880,409925878613579395,123848994905080945,324012562089418776,991725331890057584,641578937910588413,55795810796947301,799526561575217146,765049497538800964,570454058313],[113899968454934908,387912890474965069,1059280776575333052,574335086711861392,1072549544754740531,994864937321579294,393845243539816577,279938190190197794,470749210883853783,1057015029431259146,537814638557471346,740969954771169667,443553014148920197,205394193535173268,857154803259781408,560864829903705],[594859674234532311,697504506740185401,1042573458403779161,942705520021340860,729977712469766260,1036145591940673128,1107833554618837651,1060857260895872522,340818374934260430,1152772634707819950,1031002988334512364,800904689334517218,1145158463104719376,149822578602116470,218732608927157715,56879531],[541606086925895157,232561242463114856,613883545919767517,891463777796329438,1091946982279241993,785908926683690816,421082451337631639,1118416191006669795,68967706046733499,824292673767906259,436639367948173715,865930093308572171,153439934990886708,518401663891922469,2004864924],[1095467647781941556,405622932163026880,1046469434089673722,242351217669718676,272180668495742052,884084679393973258,994696922375438164,324495676878332730,288814323287825480,937501588497362858,974139493406920075,178660593547053730,757236716091930510,931490244587244402,125841917941099117,668728643445166060,229717423828946250,669251064812122877,456027721289184143,1516582],[288061966391148429,812038205257009610,533139116577544686,416009645233916755,569120532714817592,709109285541510726,1081894104097411470,219789210250413701,757358761680835906,542536716741590274,388306238925639720,300649576116404014,32948549112394786,1086597527148250641,232790533418481611,943195005732616647,314401823443337942,503450664181805567,932768065],[763497624438712396,641718432359625002,327794638569908901,116435879315516222,394359134742182560,118861381831389104,506374531978301788,905300782696584398,468195431486042845,939724933477651561,210804830171906781,297581674621362678,1],[674493014096086908,675253019526740998,764415952716110478,22562781796865237,965722310107115132,882193165427776885,209315274436043694,300003504807654180,528598192170891967,301837165270929801,1018236921556654330,402424207072031808,570939154960318856,174938592115238728,764708511604949390,7063],[581350124609307317,562459707695748316,607448854926756370,209329933389737250,731483122222267391,752555895604744086,155306134554203009,916930352243631636,289549557396820954,41827577504445589,467369929655379366,883686827663843219,883587509277802175,4222285],[598096211181592495,934089619930600773,1149123086396919548,641494058300871799,911571653553976920,493666844605000275,222809039843715947,571779803113023708,181272939069541564,575623741318839991,1046244204074386757,831962318296337707,242877229616890642,555357374915621215,703308150930946943,1067840094069060061,321780096255883485,655849874436866693,477220291232176049,16],[573596077730857115,98742321797119949,409024582353978631,262332365462938170,171675127023224179,429969001262977690,509050306672471272,432794030904664179,820868883229261503,748566113030216631,548192812364339668,109226993090772016,1091504286476786729,959560249116874813,29547674800144190],[424312194593165338,465593326960108956,664041570090015873,570117222288810852,998576151062345572,687307904387697953,113190802715277016,301574141259103859,11203201145723527,473221128110792454,1123960628855864463,1042455906547829537,862637155000044080,447969270360733693,622905306611754372,76056184221317541,628889417470599843,1046000591638293639,996598039047120664,6819222],[684550693735830784,995691441257191294,762663966689222094,322958509370422342,191204290811038978,884361616326853009,626678857121553144,918451838118069118,781973019524924359,189593195730144923,937416251886721257,170851991425443269,531257889947857931,216649519021164426,754635331379766400,1811],[1031133516387121229,325634744014477376,130982218069027036,300631553817692798,1021201614885481664,487829423531596258,82490355285628580,662980507607401516,988383183983238079,138857904646137643,310216129595162133,442094233294860355,1017437704543094963,191726102317491114,865923695346774287,523843831151599585,1047006358337641025,255865184598072701,222905],[9014067790319365,908790924121100161,217191951775229838,1031244266488637791,279570607078814707,421380027454217174,593378720572553555,418499312283156970,623590655005879964,988698790045590410,842393239808184643,22627519051873546,862177139938792204,12319501901],[516566444563466614,727446425113191216,1059883257436907612,977355220754483663,11614922572744755,494012545030830069,469739030282696289,616117839960552354,843907158424843417,1056919669044692684,117957453136893267,831247913601122910,604803164824588650,980657180932021923,350592850973618316,599565537197062079,415376718373273477,772876199934767352,99484125651921],[763316986599399614,119512713107110989,329740243245255184,437463306512493176,976298969323940102,200844179093298747,693107368340240029,107511933084400566,435592742610893117,334171094247618217,454361915526855444,707800799242277717,434550821989873960,184640519998751318,685695678277423540],[634477246514582375,66028561229604975,1053094597562271269,1066857152892055203,80585920761784813,535471997191834586,430335216879022606,1040693080585682978,290996801093932086,976200475468537681,862635492497611159,218864359922980392,863884914804270044,826872889370591251,606911494060187845,894450799703652400,1039981505924248062,428949778571986576,920626818816529152,258286311043800736,1062171363553498661,1097169117737381689,1507239],[803166409713273673,234879577246868175,7054960887041770,1098853406359564348,812588620996303630,654111566442569779,789173111431655612,26952708074462765,273426288953417726,213055113293924045,560401780002217554,237086319943264142,49641676875900148,505383704195346706,822667678794690887,689771422154582729,511080513327185501,660160141559350546,902477368088392913,1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G11C4 : Array (List Nat) := #[[81370858808436246,998271621110702798,993380837098676718,180326591533078708,936804758763660731,300873780849903066,400614285695057731,60162946114364191,862139988732640750,1135480789215753538,141426925935344976,736843995078039209,563221799116695419,86181140006245543,809456434016161968,7351124846],[488787942236512162,363126336060901708,142554775704231361,492184003800817059,39444428531908553,802661891025647556,951360747532762984,137373280779954618,584406924420844137,750253894568188735,34234900369160404,1079185394945223417,174860453127944706,50821704600869107,226041951228125942,36064793442081875,741348265698072535,976381806489062151,599211234266642495,6259764662342236],[1051520618466599132,902008250183092777,411191796264611320,865684498365614699,374266971982985859,876108217943581126,740203283574651012,985908542871493375,610029794156444627,592210474358016142,1103494451364392235,427478186168440915,899417996879254244,742838565704],[660713617174282011,9076917855172524,430771564405497969,868240539051767254,73700749282976242,1133984499793669148,156792917964320043,137428337285812697,1073284680874174277,187400191465127486,224333659514527950,827398219862673348,107332509591841740,766997449749462723,913446433215478124,326455669005912629,78365042485747907,14282006340398],[59892554783235877,211768786795104291,412210581239753487,755814332085554303,250496712111221162,353889358289860765,913063953287307650,1057821133752794256,393930592231577822,150924209651651992,957132156110760752,202045391888326920,470172774794499021,546080313074721453,109958307841893996,42],[712062321993171315,792459977001125989,259853820336511403,411619921703679708,797151102114099972,908303891090804106,78715015438188660,857160428207033871,324505284151802395,572815997496469115,657251343312111781,641398238825358152,159019749342432530,123559819185089097,1059365616481315816,800823588393654201,2369768224389217],[353582725863896388,854832931410761234,34255601512126477,833958278765996589,438489201334104955,151658430878784972,144774848975597011,272055432882448768,743731699200141216,91154399801277559,819133780766711082,572494201612220918,745265495764816745,92302130667302123,67577584541298966,198716096390082616,635410637513913420,158278586492454318,213138798435373551,779392798375541205,697522200839202497,609196701652768059,577091622488392259,581],[1115851207078021678,871867202305458182,656936807574701557,16653420847959533,66354787852435909,566691885160582673,433409100436185801,512336681207209366,74983273409535159,14009714290589119,396087812162311324,707352879333763969,261105250288854885,868562418093025539,257301748543181389,404960089995053093,177764566531581330,5781582942394669],[284608751998699069,1030064266922090964,517588473351431144,550847814392530488,112841696806027114,80454877532745979,13327689104092214,431752974672443984,318786865206407476,293040065595481022,56529742211032806,1107824290086636477,443872719930713744,112374171869815386,507262746530105924,30870],[564675038566864003,64471007191963876,345180688831408621,83954805478820572,400084490679519877,1006251941716749250,217062743050801046,515360341650916490,451858945722367211,118965253736250976,38984967175517547,758277953529413753,295405810985224510,814563337615022838,692710620342484996,1134688726421398291,1134787001575023117,1090253908424439743,520526574068737095,3033918441568349],[777420536688187406,495181529214025911,6344535802980872,39002700307242715,288526091647030163,707498076215869413,797683689488039728,45088724854312246,373382658409053210,478615164074525337,262620145009368435,944185205224449658,122914402064888052,715260266221521490,316908492051404412,744549997321699636,498043861478570391,67518538804204581,504095242840891289,294273322308999758,88929396],[646138799005279453,962955839941748678,426629169421205403,644276339403185744,751801105696575277,684378359703665036,168059223416084693,935000889380851943,182806804680317865,303340451937071172,354775091357866322,1018510585090698056,237786547046744661,919212401806008339,1130859929298241686,751890992257763282,7],[239949592691362379,788839630194371169,734514984828018970,772206004147532309,643201129730736296,866609951025479092,683379420456036666,696603239541708331,738325850627736062,5967094181403226,451768425952077608,299974203990681591,945841297718553388,1038437855872789788,41220447823310097,784267162777629636,364720199090798829,590152426636375006,72947571182934968,55308322428620664,10798804559099038],[234696267330562661,577715280990174661,665555586867887517,185305706414458675,593573325671829996,103280541921113707,271285162582011638,395587142202900362,486396247439435207,36901435061873809,821455144287243063,757774605635701538,113064595633346312,651493738454476967,573262679561061455,558229736605638359,1069065883094967702,1102851313826592822,187171494548236170,911209354274025052,227421815240881785,328399455386154955,449601326233255827,92153755173145177],[187545145491786236,172795636245495770,401519409624402327,446654239485239346,1023766962098431042,828880735638958471,466725195424470221,909470455850260110,670172322281509161,261855275225957473,1075225057915431882,712551742701232120,585829372113204739,272638902676457589,165261978273135558,68658366152199952,206194107813],[435862981141999295,96717678203647257,565907410644628756,1073309398417529107,814706578416239891,390894305163554306,779501168054811409,663894594128433983,673888806660635646,94977074000415909,1127203188798462886,295747891354428511,152253216770140965,483675905375923287,985318869356169307,1100487559440777447,470569389394779543,6557],[419555894827986221,83499213885554093,32317065273916775,431875962273974994,449970964570102548,577689024423551111,388893657379742667,174926759320971058,851965044762789787,293413945456667592,299225908424981214,1118743294105668086,390634050561666588,949919720845000890,495707993155649416,744148663295680799,303796525821485604,79283167030],[331523578068485862,906140526329975901,1056996380340180870,100683254870508696,1032320028176279415,590829379005048112,310229407298414857,774586048112334478,445438562273265234,90402858524702029,411430865501503235,163854913317970467,1100524322338263666,1053141111850173147,158473766782665311,908895568468430745,1084175281725247489,420843469692174858,33411834],[667824346308980150,769506874195024988,13463910211198047,966852851391932367,597373618440413921,481963134307340941,1110328769645121069,247543597823120650,374448849929204636,734557569377122682,775966229667118195,66792371742761430,416798450878961512,660817955706133909,882513435538460215,7],[743528259180827515,679702326198791491,707063143894431491,697990502867245979,439049246900341195,201479108816338672,603717669526765508,307286094652687911,127940722824663322,43301920703752564,149123697100382938,835603397702559986,281778270242425542,904249700235963866,788174980481059507,620359494249105989,18625],[1062006780917640795,158273770558988746,57443609704418096,241899183205033279,893525100055483255,706232709393010956,1003997640068513310,366032964827973928,1031859027544310446,1083676778789634857,628488088579551928,951902799039932582,539772433641036642,818025906485033766,126297006087671419,439056625131783113,240899356183418],[1089523086983718229,578613496372433325,793664131527656746,801753589714437311,1026610014896872847,380665166305305585,385932256886912082,109592487822527151,566403291504465170,283643277214600871,1029899006087445559,676971517839186860,161691725748175647,5986528],[859572648875421867,228924763744497419,3187018310721]]
def G11chunk := chunkAt #[G11C0,G11C1,G11C2,G11C3,G11C4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10P := pageWord #[#[924720872747886528,483649803088672802,990551487348256851,1038153001565443753,630999840663509911,841899168721495790,1054206476885239369,477024650488838646,407134805122381927,209691873726329960,340938669351860934,1023803733384118319,230610687645520705,187478949282443816,737178766022668353,21298104096141865,395919268331687985,337256740653346931,999862883334819768,1044347965161607877,932606522683392953,1013305592462409998,775114398512076314,951102789946894512,572199121027990968,973810410596285321,85992841141976622,1077278972383150633,187396572008900699,380275933837946922,520629767205868731,395130030999214086,40469798090024658,1014675030824619924,198676512600076310,283789726018366706,455120420988172132,958006343021157854,354943415859014309,48126053019690937,681526685557568589,671756063938949199,186498645662453285,1099666652180572994,1011113737257370551,1148182869497388928,905732531601109786,90703841843045107],#[856959556027631299,401307344565799890,82831346404944564,645316138219955138,23101434575776686,199474332623479916,326949842330034813,279898441348712023,1024807682979557494,131284658598640058,979310973371038859,291138498162075630,1040147472424645801,574586647825624467,1004019831891368438,1140517419216056101,847054351797695389,264313175398259830,734183191666454521,1129442150772143041,557862966032654314,26170402932749561,775146756257967583,1005151700944080951,1144218474504323200,1366862845060069,947952099295454560,973817789470563146,828868287077161662,516453284967441881,488729220821830984,187335461434330250,135532635383146607,571757289907595020,1126213675188767290,645425442736746226,481364510340502127,1125356374323076299,837053879747169251,744741262723541810,255241285492862126,231333587880860296,327348322209838466,200891137320339170,1042306496637791425,195002775531498303,531236786054895813,360342387023653623],#[773013980099978502,271744753323439605,928629435501862020,787190629242617967,556199719940656150,322438869509468564,461602073910266563,703565777425972106,213985773420882637,1109108385146277243,187263335770034570,16461246823131600,199682513466339719,1078680700556291134,15488419725973485,594769894938420619,358456635286001507,1063133410090331825,220541326572456406,1078985596409421172,732352193604661249,344473611964786113,1063424274545533926,204647735009701075,253027935996682934,772795258371531564,76117294187660200,743721425767325809,766751788546098439,748411999225111453,34115141610853431,204601197725618399,585631928087293735,613575936725801395,1063706322104502053,199845921867704276,181357403715700916,630866923308607289,715301770608482035,168639387364808037,1059196823030962267,621041095330115664,344814368543769273,527968927476596130,715938590233229314,789476910419053146,42159314577501380,217964711084877526],#[216801465056164279,170923887938449004,97677583622753997,31309167824425041,479965326089437559,1023705101100766305,1011929186763393584,652028686369503719,383040137384306148,748565995786144382,686997955607741776,327261759274053723,384204009261253112,652524750168046614,843649922336162306,236121880494213194,737951874545656330,280939976683766056,134271818118004659,912634379607967222,358884342717395010,158510785100022451,414698009098813628,146092407932989259,1030445588943568241,436171603672171030,40062730981597900,154927746337041248,378108320798946445,406952490573003830,20543358319213778,907407556665045571,226455587362569841,1011525501238255038,450528800444000995,258504737976788034,32872366327401145,410053126796759687,739772744940857776,463743218782979293,50238129293777443,199949143398946531,1037423570195228019,579656323187651267,1052309476411810194,762491098294713972,969198157724905620,50361397613260024],#[489691808030485048,247566053341631318,972077485127659599,917003906099147832,265953331983808844,379150793438294090,850530416655232012,184888574037429554,407097297286385255,346121934426669836,306766704524831941,118926711757357345,568685881907552884,619340284388416222,657302485541150410,261120832756298099,119127344363309296,978898112046474454,1029000622622284038,736350094821319619,954928478354780272,276205018199901121,342152893503632334,732321325231239459,573912472014355857,263393122279831297,407256765660989678,364047415365142721,977667476549698659,304843879435708176,259651544796942912,864919759708193484,976444355010211394,791242559348845218,338751134330718703,585296464205803614,1126085812419896251,1052901511164930712,912299236823587689,487316424294759778,475413959395890146,653874445675208389,597479018978471145,194553036349806010,348568110954524663,675753434141919758,614654040882084780,383308632270463476],#[807493345620429469,991286064880730952,327029584897760914,1030969294986886259,1103461315457815755,629423190065735193,601585860035315030,990872117460075784,157133486366420728,978279565338399839,851809487863470057,587478797721658928,465039846416640975,833690058314110374,269399270120850184,712483561987786067,718720722523609006,219225462886810004,83681398745335995,1056754378104246888,903637570802985167,67227386437790131,972537212154155783,58733481837901708,851992162295823431,494605387453668782,265502824329292021,60403553967128639,1053860347880701226,518442989991126766,929441044189022403,41029255255740892,393195497361381097,644184084756236910,738516844885712330,504924053832097869,726457317644624537,94510980442371219,897041452225301707,76338773137241283,292001400398387916,20629981360858972,24853475573658884,759732036507411991,713300351853424736,451880611731521947,339851865217567186,451109712023525295],#[1033870897042337985,126450835863150874,784315344058354329,220659477314982467,630897505775621464,466973551759471833,711721288671281211,796219234543074838,359216408770619480,28945701851595212,545316474638211925,660965734366240794,9017901780225640,763196516950133085,508465372926313348,716959256224937229,373494523711430246,923955365411399606,73436070208721226,837883205980593408,921220557900296296,901077737611854605,396241931718295039,917166480740642916,802004193336821935,606547797617969759,409613281335847668,997997583806667632,18140775181982602,985898458480347613,239372166043809806,412499518581970136,265655782590905163,870236546606141608,198649483429035388,76063443694985757,26335075337857411,908668148743673703,1023606062801542403,911490752818936763,684753691406473670,759276596265010104,986387795523102031,108018377546052582,782536554479042155,26697349572537612,937479934778644411,681202556335829099],#[73969046064549471,1126673255680162992,29699167108036712,248457207151667331,1054465071883319614,1023616176130317330,124524410655939846,117388984885568651,841871867385617655,636174246712110713,191926303881764270,1018519421876544559,581570282266957242,154031620981777815,1023723413493215309,209033340205431784,444073962480116898,326544606345630831,892116889877932833,957201158134176035,604331737620338848,249590865586734462,47809032264529926,355436428613742281,141400817514738190,906797331615849801,739179888817619907,2457390439654067,40613385869070546,623720401788904788,188916545700555747,168326795758215488,831458263865894088,206680684442128286,774527175867601838,903797602586465692,491518363466919307,953253884264726190,647117182191235139,185542670240555198,723016156795580842,383490161072173178,852886242163906265,1053607626494686546,657498073018036305,1069899009503376140,1021258132552071721,77604967880173458],#[239604040757173603,644597352425491000,304806904321835828,877877831437914019,436495806609615833,849288499332749298,898391546329422130,342654338970612921,1022956822865707493,1055368553834040945,851758478177602773,217545752896650894,898155767168201058,320710512908964995,724548878609207456,920583978585578689,170957578964835252,685397939194306898,636445208968590076,679806282768378902,142506832339537942,589457501983279616,193602708143084301,480170137947301614,24008908641488487,174850555707771307,264876100851346036,13219763013447313,765208802038912599,21291428718184941,712227591358619180,1063774940748455578,716712409216609808,1141268167730346176,982269141434178841,296955149682797797,688042297522056563,193613768982838664,21195786181269559,16402677730807233,75941971891623159,281140344044435639,776449734898202768,185877045575652726,121751788533068865,213170581939304336,603211510031432340,597750299714216160],#[50292867400913864,374753337846379215,585827750428128588,767200290453665945,32585862251040801,505070493327226969,971363226822165150,1147988106928118305,661723316234290017,76033841261054969,390525278188411802,195484749523136996,456224816471902883,188522144721433938,372231654719736682,879774949160346768,867081504002055197,511733412930005699,1127986069280948351,410153125526600129,436464157062660976,425159055280241087,422788309949160202,260878084347300761,30901363249472633,1127673153561828139,39461862008693412,1049959562897129559,20893437277648292,264444452026281430,734956608432550048,48705446076726841,699226558846445295,987862177073259175,763668194467908725,979265415735198576,967430361652016129,239065889712109852,407130899095262273,751586653207898754,325109646120161284,210872296053707413,1052769617587734026,450619365380215556,68619330112122499,821251838601523905,615512864515895609,42512995744519902],#[653213337008040313,124888191589737446,406633475177656406,690461590861260723,265813425113515289,497127701654838325,562258331502944457,628748041725745186,851916292990215759,781664995783425291,1024011086456256064,654672224206720025,132861147456534947,453192848212667634,339221606620770409,490148796077313435,684484463839839810,383594655544743310,196429644372844225,36475932651191940,978723092722771976,1150318806683329158,720588226983596740,914969907081982016,931725039890797225,44150555232225654,145500001725726742,213815890815963624,36650506206843590,671201718655373370,300962519895886288,484727991994814727,940097356037178101,235346235232361635,677887796947025200,300391462746688244,13126644831517691,751874675187543214,955615949594467332,519457778955127201,853725906125628918,602293451790445774,198784147779793299,405605585045636046,782879428460371535,73963255115522718,311059742075695112,407159433871244901],#[1047202211526662742,1121447753526323849,668480098472174705,929391055556981935,196573722149707420,849733774837772363,940507080570351778,905184700085643966,913533155796784883,486719798165450483,483083539389702331,823966620896793237,231284754771711426,166851588204207440,1018912021326999297,6220585687020221,991303900785487447,306991964783288248,34217750578217615,1144605248571870795,801088148727818807,612815635982113459,950939473645670834,986950641150521698,744168086145756723,682528486817708236,903005688239414284,20022787880484003,333198617078406811,732491916079049694,893887073730627979,1052497477898754357,342971064601485268,426022648224793767,588228987610635109,8731059626795475,765969862788909755,762471947909502528,12109670627617424,158115649359114853,450617405036278296,821607420898386017,1034885614266113080,1135063523103420467,17739641075313857,991456029864628729,541281596119153056,849357628501823522],#[609770664901219521,551492631046919542,525352474083434443,236932406965892528,148024273004138880,1056137322862272198,658458926118896252,18988821128885185,59395896245165788,1027766376644877609,219190680284276893,585196708325220280,1071784264459039713,627059329860241298,517078597844623071,931284156323590811,595330757528370749,949186951861437238,146019354351125847,187905418637394074,469472513657084557,19326218454143418,991084555369429962,1045468770499007108,993047451574429110,842595544362381766,74133823126625447,1073940507801601930,833299181639333646,966662012455656856,111926410978359889,860512787475558976,788193250506812512,747061722019721927,466358735771970598,371411062554943427,722076401137131720,578914596506971679,387313354396248677,11372353973241504,844357471120180651,131454765801048695,643392912138473156,268561205251610098,310304491759228161,758873662523736001,9633247784407561,224419716547312814],#[618465997794540467,910593551844218816,155345482325753913,358310065689249806,979721936960074671,1015808171001847269,271993300348080960,986093509794348438,671709893081486533,933046725394652569,304294948792931501,885676089174896099,1036525118850794937,176564980442575491,656104357893959413,430862958143330312,31526037764216146,41850209149481072,968371375280970882,131014685582932930,664304995002019988,927260437660858636,641159084348347823,203303316195518195,247497709445103953,703062568799237148,979054967799778443,814547239026181994,180072837074610094,638101787076012277,1059906687689604345,639140072851771750,544241593594581043,491238698927388841,1135357557009460478,852021909812182604,609255693610335311,674150997349276195,409809341323227229,1028131003916852328,498670520706510034,895395672010166945,229318696147266777,1024797531228878744,358951937964538384,67924408092044211,400988972662697527,231404288951790451],#[34147411020941945,865898547984263255,902483844840286666,825401442306944961,416508934942148601,350647530523816054,286785535568479370,554731577870183882,327294911972177014,930782858015152200,840911326214030650,340260542191619254,268381614427569311,94898465646639624,856876946449117206,1150257060400961344,788478919486977338,585188557044592758,635355110804099521,324796433318852015,783183553153003571,817797096214527091,1121649655642195013,320854433877293080,27784548634402497,781061487844525195,50035059280039959,991120760296997771,482577672535768393,138042751807218770,39013430093946638,1062166996733079900,341119121444992762,855327386285823419,743283341849725897,541613065437385846,644115021364694776,866198518442341674,73570603428113395,1068513721421977995,821996656738950026,376927205018742883,1068737381364485825,569822728358180650,517207333352066536,33365213634225205,630935654608033119,792413203513111957],#[25358450262045071,198537098493699447,990065015259243862,267159039080434121,1027469822475048260,27908776338382054,444394639892157169,574675871005777106,459590558589687574,805973525910350273,168710244589868487,506214163610642573,23120376242990785,332513932085966271,656599763001715917,45558168380126016,718708962855132387,325993952342049687,217042727521806262,70186790950517700,624243924604447192,1036931489120066641,181174857093932575,512222221251088428,195001850206520207,891864394221933397,884123686731346263,780613349752183862,968013408946265226,265259460211748902,760935256537753489,479965343807880301,358820787784147829,889984383499903946,665548602154204078,489286551434592668,457580769782655757,400618065445952746,233843405878092458,464824220471291058,169914047403887999,932734769598497717,739661324381674204,168154369594298530,656671705583021807,265386628260879564,1055907707510920156,621123415793543700],#[350185730882012943,914524019692600074,985071940953296119,676750809184114840,710963385613300144,512254588995977623,154485439489331235,324369326068465041,961100070573958312,46842633095566417,971505284769124502,294330904753467727,926998367277481883,844604877674957077,280981810228402113,33355281564730011,1078998548388358003,1007962209523068957,1054546978076483777,998820165888777868,282630112702704583,776421242112211913,342239972778247506,128029456018680870,765320661685969271,859718144208745784,727798223583613901,790181085287412417,190110161244354910,385858903856553810,1039249305795688641,846071382280869871,850900316789387342,610003272858416242,662727346438413738,800201207792361976,25172856176269979,625862352852391971,215572416429138144,423562769807920140,142293607979228566,969370852179345825,1019204105037386298,378069358477372566,376542294697411380,218523230531885505,1052801779138356776,16270011330920966],#[142488632950787483,178872734488521481,746540570164410421,50472833281566097,786344208224755349,993454237030147442,21844653012103018,1146521958025369771,689338788334703158,1018692695457148609,270527328292554759,230184231395910563,1151010603444352705,286265160724101154,265649545707872450,1048065050452190363,907836929494374674,528668733492034425,1151439490172703163,270645818053590421,338404692420894948,155366618524598950,1049827507488127471,992245275903048804,174558954683571353,987200133194515935,564720704249407936,394587340028740874,230780489953562002,859833867283687390,439119571396116935,779484399195309541,391097538439047670,718759224274382000,410232170569250850,694195836766987997,788319309142951182,187886960419687625,608610895848352503,230364462937827086,586629937696084524,654689942174887796,193100089053446181,309126478266602308,739198282514391546,290227852800198450,700548805434591323,327002003196506693],#[303154297185840841,775004771152605690,103233444612578792,545613548688032760,114180770054790450,393186917867431491,552126442967778157,611113596942530526,268028866906984038,636750179455729770,142170523152685090,759708476728078954,643494787653882555,998705732491582740,51513744967371209,930850532538262451,631013452531186726,690505657047880298,34596898043082395,883800025173379103,879772942308910579,254872957319784921,312828793111064132,923782330971745886,140493683370776846,555540277595048886,608684383843491787,1032566397450232205,263797157911108343,792603751321233426,562968390018070903,195096725034744714,971829416098830977,30444459180081601,847107001597528859,218072224289038188,264916443500321955,18183364278253048,278950654951350513,918915822914033601,27955764619305]]
def G10bank := ptrBank G11bank G10P 18 8 3016
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10O := pageWord #[#[3096912056049664,8445967590293518,14076979372519461,19426309935697974,20552622293676102,25901746597724237,27591215134670942,32659001884172389,36319001483640950,39697594725187716,42231419456004238,46736118829924507,49833099706159276,52930080548815031,57153304946028735,60813373214630092,65599616335093983,69259615850651883,74608740188287226,78550420939665677,85025995057402142,91782837976670517,94598550084952391,98540162016170321,103044792670626143,106141773546852720,110927947914285437,114869697385136525,118811240647221659,123315871301681579,128665270534013371,133733057417777611,137674806804742623,141334806387405291,145276212176982520,148936349165064711,153159573612622357,159634872785359401,162450584876851768,164984547013055041,168644546562163276,172867839729197659,175682864458142313,180469382389379698,184410925752148614,188070925301265040,192857030915650206,197080392818959024],#[199895761229181628,202711404567626438,206371335397266131,209468247436550878,213128384458191598,218196171241272058,223827045584552718,227768794988294942,233962687954105136,238748931041035077,242690336847381330,245505705274381151,248884504758248298,252544573026833271,255923166268384131,258738534712152975,264087933944456089,268029477223343020,272534107877798845,276194176213513164,280980488019895258,284640624957629416,288582168286839800,293931498749330439,299562304339567642,304911703605457966,309134790630847549,312794858865882190,318425733108479069,324056469844989039,328561306775348356,332784187558417554,336444462002218145,341512523747108014,345172385874072768,347988029229311182,351647891272336597,356152590679831781,359531183938168052,364035952048358657,371355882359981331,376987031547614508,383180787057702205,387122399089620307,390500992398280035,395005760525247853,399791934859126143,404859652989871505],#[408519858747766182,413305895609099692,418092207499396544,424004625488496082,427664762510149092,433576974223369714,440615635699942918,445401878954653215,448498928483243567,453566646580397627,457789939764233804,462013232931292766,464265445196093035,467362357268924019,469333369485260413,473274843960743558,477779337176245909,480876524227671714,484818204945495727,489322766880483004,493545853821974220,497205990843610844,502836865119753965,505652508458231551,509030826805073671,511846401407268626,516351100747642653,519448012870833964,523108012470286134,526768286897305413,530991167663585106,537185198051587936,542816003641825143,545631646980302730,547883859177977746,553514802207143836,557174732969686959,561960976140482494,565058094388545484,569562793812826080,573222655855863785,577445742830913525,580261454922422276,583639910724995085,588707628838955034,591804815890380846,595464746703239226,599969514863777864],#[605881795246151768,609260457341397097,615735894020192380,619395893569333388,624181930481023133,628123748671350957,634317710306298042,638541072226400465,642482409262946526,646142477531539693,651210401787140345,655715169947683084,659093763273124125,661346113027225897,664443093869865263,667258530949224763,668947724541122885,672889267769624905,675141480000878934,679082954526706018,684432491214756207,688655646942845315,693441821327042960,698228064380402080,703577601202690486,706955988269033924,709771562871232977,714839280985180638,718217942979774958,722159348752570874,728071766708124170,730887478782851613,738488746615425577,741586139909216834,745809226867485261,750032451315055198,755381713074858603,759323187667798655,762983118430333580,768613992656128665,773400235776604844,776778897821530814,781283597262584522,782972928293448408,785225415469701856,789448158713133800,792545483237071606,794797764238125826],#[798457694983863050,802680919397858069,805496356510784292,809156562285452081,813379649277279039,819291860956937035,823515154157546334,828019853615397743,833650659104934784,837592408575810454,842378445487500196,844912613815692209,849135563335003069]]
def G10seek := bucketStart G10O 1024 12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C0 : Array (List Nat) := #[[291028302221240082,163749868805581956,747076877609247341,201906549778248404,704849646151969726,293367647523521146,151618467918689369,462545977767658668,749204631268856155,1036854721274939308,649042414194991299,238712404959219092,488307841],[820667462520674197,58843055635574828,229717538087941147,603223868660542981,67311871168993677,678637749928211011,674861494630596076,991087046091428511,1019154076671278030,23452898565565206,119975146797417607,671973490379550734,153003627737],[415532509723681601,346222591611692568,897575901596497681,923893346448364492,944831577011234306,803688732159000806,368214152926898199,289707626358005645,116767742703],[493698881427331454,633520573793976457,324176668160813614,79965481299894327,918866769471402827,441439298101549091,795607671790023009,656330863351665080,760619728878172169,1115399926366580547,813182376043595477,902542858428810506,10757740679167],[341040374608457012,527726903047665520,1151343023061612815,509773871627847702,1084698464503135794,706881275549351839,533987882073466095,935348929811460874,1062432409037437179,519301349070452894,3351793],[966129929138140549,41003984930907525,1004611537602860319,177780297647916004,45090487991013520,774969450857265003,44077928755278282,303301213402446151,828024899101783372,1043603522064567393,11186947764987],[141207022247982469,573696333249283549,1086522914295998171,90258559739292598,131201556422726815,1081377044999957735,491508280758518853,121283688398380320,1055985046168962752,512837091192030086,490647584940061425,815892],[704333492523507546,628464255349732606,644252784717388429,987546364116048176,1133614101083202910,672157030401793161,783400815540375455,888133584702254792,904458138],[47083045317600655,322573257360801437,635315913469113775,220920885721020370,447476770910633522,900465540589350394,87535744154443371,493939743680241955,480470920270662431,669689430096652865,865894355529276044,782435945233801313,833940],[750395974571218609,851076256578958583,414647541841469330,5470565295411784,337891866146140294,361061246782825106,267072999177816531,229016065749201633,457135796372586503,158627722436618809,452354511179847777,682993213013350887,47784121667],[195863005442244718,523366456334449266,673116058361469480,636430494791809478,197243335931989400,439102886499976927,1056670940714421324,344796223989750689,854286043739521214,885531174669920796,706125488207721536,560728222776820605,787541222915027474,158441372914791599],[509504908218374122,660298388707535988,325609450740177285,555669262442264323,668756793439214254,365682068858798239,773453876037340007,238658695057881504,493805279134206007,850998956690300163,5095899165],[521457456584552490,420683378080977457,629632369172744823,312375506145080156,715562642793764636,1146682869807128502,1058674921163675279,200577232089007292,42828809974755],[917347735545025003,1100680486683268664,504654334834610365,74715311303689166,1055529666501821420,165599386253552885,214173930253734352,725497116839617334,201596700014345055,12473],[758026330535993241,236307199936139083,551162131873756093,1095300536940691272,226826970559215214,107014754294068450,444617223212843236,984073641695227944,1095417736163203583,368727999305949536,116510732805223312,301415691493459434,637],[473633696676913013,968255652658303318,43225204000616959,483644780766937492,736736318683374643,126989664931114332,290728703635247907,325018953133945602,165061460607804089],[662215874280731015,921249219979171507,1134615280496137665,612906449713918668,956855370724963486,446202766544846273,784819792268907465,775317967905781388,90162807197419439],[443261558643621874,566177202116696928,825912540827586379,821091119312300716,35926525434640268,1134192633666486637,815789820987207840,179939932591602093,1019263613089337755,630397608116892352,1091027519025007730,678191050785458872,27],[733181045589579696,878018375209242739,930452322488654559,282853033506511971,644733362053394149,647105124798934791,90275753993861393,495175630084305065,880985628014195803,696377313133614769,275655566195593057,297520203664311596,747243766381283833,79274527338],[415337056283552621,213233882661179461,433648088750073124,696472853644805225,482049509861173959,645645328024057661,289460691412361341,223811505553927941,270019060762297762,2317633],[79056462093643266,636809351994155990,420346046655387366,40993081426083407,242022730242501179,542056214880763227,652618973439085354,605561706838969097,1101149573376472461,894152030667185719,226776445464435590],[286212046283028061,614839321634614502,454360502254634740,188760174395984753,702786708599080357,939991288790617299,1022808383629594139,145100779906159867,609556734983672357,917756940342387266,3335455589080],[384638453634228043,244650456936872661,457502590511316321,388468698718205122,244418562794785147,1033145479931423721,896135492469388065,597155659118833189,538345951498601609,565613474932309588],[635798190400930583,528153561548748712,968718393898400140,830207480583319349,190513820418372598,482556487807403077,1010003843779293688,822481636642754432,13]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C1 : Array (List Nat) := #[[804935230130989045,956198228224205288,202817446135589232,1094809251818043368,669224979634241603,347400190200444757,723852835523595919,1152823343674801612,543729368143820930,906274019434630453,331012011216627],[345056294868440698,526760053582273298,1042544879976512279,2119892792598352,1084761780641347756,190565937976861327,738522048744640143,197761312479785435,677761414905052651,549353778237348992,104174257372460322,905131790850797197,60188620155340490],[820336432405091429,910057554545047174,899493182518785052,376829490562533041,389177526764393361,70969321704974030,1028678018570194612,461344051174659652,891590164810874151,12894090223],[784630268080427856,116031665006292673,1128652022174860795,42528633741825895,1097537567502272551,1095709026251115949,1112452059194131011,636272920609818840,1065610980795779531,733584],[1141591233762808774,1072783376155723326,811825437964447019,1037355853607182895,685190845020407041,440253983584652401,303170380468568437,844215091572736639,672642482643020743,636104603018911126,17006799923],[577720530424382125,576638244580723808,674841740937837277,386694623449177659,406925694945340513,558458656618252388,181355906549363528,477272512254207495,703728699929576158],[364759811331866548,194187702069143394,597891205534331217,1078348322962834041,254350696819956277,850370257975463843,348911723228136094,503673409982271876,565416680060212868,586192874695462986,38454580762336871,120278841273569505,83655812],[328539860791710580,132677847877389033,1109666739953275521,915466903534323251,1140524154594656043,632101526234140668,35232341866298044,571155516422455669,565538705531990703,280212977760399894,641350779685105593,329133913963411089,5123169477852],[770583469137329974,154475654341594150,13129286220021097,451764066100720772,770451180332435971,841662298801730101,1124625983010547283,618774670634740972,409165500428597164,1748749],[72571390909544388,85337513029937730,41206458097339345,78443543610573339,1138397767060794653,991113402436799631,74054863431844341,1068837204146654621,981258661203510938,163269179831153461,1124456476844578961,586899656230998284,230332],[538807328317110129,34445657644002906,880185951097217698,336183297854372063,96760758771179543,266444015773471505,617805461120652323,518509070700887008,748526859422089081,1325403078139324],[1042526996445456898,1064240416975428574,912185995545735477,762936780631911035,645085228500338734,1136650036580396768,628298258039958224,501609343727115356,834991333147108339,319636842766140616,105718446086394],[848720252982648738,733872079451524769,988456087036935390,460167877107456589,694736465789913782,620472560786676572,297387154364300303,263859109470409723,794486633032673693,579126031970972458],[537267869156330670,882135242583439715,561569551335366861,909748943405606673,960984434679114688,418241885430069705,134937417486071782,474319928615497654,903142223543846107,9691],[563088349086187691,770245734531852905,685416293995149048,510024193852410772,596295660093931370,610568833433344363,31668265403137380,869620330997260983,414832545438868857,1070411160712321801,861829792907885701,652352974380864442,674136938934845760,752659122527672396,123543],[56529896759771301,487231834445215010,197337627457614780,956088646865138533,1115302904427916886,471590062615816908,279307990485562124,1010791550241644653,182737803977090102,892989959971119823,1118315818150920786,1493581],[752008970192601848,933971721145617732,34891573579663224,652156912453073084,1092953163405820021,155252955753867441,270474524489737366,542306285580163261,339606485216489955,3877518262656845],[765039067769470744,406136791115745791,839170316310931844,29278747193840830,153617589428657121,836748883857464757,81199219593123941,469538675202660066,404041228239528847,64097759408674059,91162102097494558,2927550],[1074553922756624691,1085005369753701422,159620968440672920,495383452555013433,281120060884858275,696460349249349770,951677167550879874,292972489653986226,737606742827546694,72727],[633418879900051050,735416633068852676,477513968197599753,62799718110521706,480260309193505188,1084326998180435828,537862914468643974,589027502718684037,853438908176301207,293386738508438046,1125346267558495812,1626],[398139612746500654,834214750019521409,892531960912213251,1111627529390770557,1092579876818834686,411605967160854040,738025295296513604,830680166778687248,27531771578131],[108531283592153936,452086516119706483,937903775980876491,753534835291542000,842878799458996383,382769586277219008,136527336093429747,206547541345950779,491546315922695196,93852073795030414,686320073588729134,187],[249405978180773627,923613563077901405,482805593851866028,52545342718992864,1117447806245621017,744638157980729813,514059388884704906,816568181861229339,686724528900676074,763824665272760285,2214430644373],[755924417427371344,628822972496287091,646286831692822904,115249475129312247,69083844099331340,796404005985781575,838240316527546007,344870388560271680,125179700278762555,1087983913029469657,1137576480098267526,40396]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C2 : Array (List Nat) := #[[344212098646741183,639781879309006148,718317088930040456,883330566084809091,168623997525297980,1014815006960042467,685675201174035617,474858227778924253,1080299957755945108,182877467456507302,435297302580234175,570259157181967174,922198153820111125,379580239985652972,3378297696459],[970040313506736606,703129554952682386,820592258299111807,887648641482439199,515931868132418457,757991490831527435,573606565796593670,715690586182269285,200050441003834938,512861557831213170,121260681796542],[165884082604238704,712688168104200459,969310262379832358,209871787255428818,1142047877074714909,838915035520084008,255095484883903840,360932835366316912,735767190358910624,405203558930799776,1130776156928272831,42050],[456395339956455177,559081799687378740,313479557148123351,979017493943875048,805130554145345644,663815443290987318,18124108933801657,929118214722400976,184753039736281529,705480037919143113,705621581383601405,3],[724450815763539092,814431820882020679,661277498883084052,432992604053723491,876751261370636370,622702311627296261,446881872828043507,135618782142452727,53094936307717481,1666499151],[640096676214877921,628749555948625602,538013302900336457,290142216837264866,922999792795102676,463523429574110083,131265480294353812,1065540557223762363,264407760534695678,196688490121465],[19721928787338526,177279268734159304,219132470393213766,376875085941784061,75228216969639344,522962165352540764,1011655729190073920,830121190879751287,987225337377979319,288955181129421476,1038864052202573875,437986433017],[1084078757251738515,1052719554703020364,202545502353682141,57018410592111823,1019705577681134652,592554628891274943,668860469301597232,734581838063178366,983284059269093511,749990169630306787,1156],[431527836593700824,127567860461343112,437911760404261962,353139240811148853,100713436148189913,707482064002270157,969312636499171851,139691956599788268,877449505698923774,162424536468122531,541015978218627031,1395686050057359],[244943945291060045,244294372883201760,524392895077703992,188118903937770258,2425638304450934,129524437620029250,803391400868176900,287021360265637518,870779213933777552,20330716],[246104659842685293,115502130105942321,733069870755645384,387353840714040509,410094399416794265,684772304718465810,203274868053240814,631315271676121243,40166766836893237],[993475607513860845,773304058637167534,675987912444397609,1064470998654437445,863808615862738901,882812016510344634,313824932048400818,933843894984882502,945335205177376051,56707600347028973],[622613789533507167,68147427678325761,596544669014493661,130643391104516679,1086453927025750040,49682680129155483,299581572059275510,732080896831585383,190292436666810507,189430093257098064,591434499733674076,452212685415024],[187087649210254642,270425416663683777,418139667014439060,1121569553974003319,542464228959584636,1140275927624913082,281497441231847523,870648425298536235,188582204611789954,1019954936857693781,170762195345002064,288366295656827066,342968351],[654801173123757299,602089513553973497,413582327485441233,433420677226697937,908456659559207591,867800159061665903,1043583660055908062,366273232525307201,1002479482219293872,305967739968273670,715901328060655189,11],[1098762221015701038,830729859184891137,817781509958868539,116603167519009086,207033301609927475,927744506024073783,412969944844969535,988490076492756952,593125966411051956,204625426390004337,30693877089455],[283636254038671664,1031632212192782981,924871095308669659,601255220417015643,1145450335062378757,675456325042182364,693661552653730234,857266557825380247,167835035060172409,308480091909672741,138880811719318437,369487637655806868,52017612974],[1036564925483478047,436546705688954801,828115235925284564,428111788246563794,122313628795508829,1019819181938541989,562444268399838102,886161770789591479,547783797826022100,866254189009224491,631982913593994168,266931796522500279,658286235036],[1081117231179511527,874352387359616984,40971666035342698,556340095379228097,302143952874947053,231598505570438350,983790381167455334,1007881396973136604,77300667794678231,510046398457662446,255376972059202957,606149],[757936881471657200,15789026958297675,162875400088696832,995400446425857039,986109262341300056,300265548745807821,963510584763065616,681782804529163327,731616961303222703,511855771396196658,370090296428071613,19226582341059],[108983461734645690,1070971442572932365,713896395501399770,509592999757370179,1042283048754147717,62560352683380360,993225834367920121,236518102515901137,586158920836853502,31151],[1101716088395497499,51795859853040795,449418105483608519,190345133635458396,223961960611156943,254892040192218167,1145170664014850799,750579994683979814,778279151771849943,657758784558018878,896817749347943967,2797783631],[291828924412670611,422679744264757058,186545567635103417,199385001350470813,140182352684246818,110082963842937085,829758444251848131,470768725963604928,289143934638057270,1151169371445781565,1071178039416523061,137121166592998],[654507427651579036,666798548274196013,689900137371016522,751467633504372117,860569806121133003,262024828395133038,725451295252523752,308014469843179372,812363938268273651,708859029850888575,165578444206602851]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C3 : Array (List Nat) := #[[282760599388034688,1040362587747017989,679562708348561471,695343774082312879,47730773353534113,5431693235583625,881671686083489161,1141797170522449202,1096693996056478999,907320304950797642,599797530577476157,495666547490203740,8],[1051582566266898091,425431691943934248,379629221375536592,45673176728775866,248299238046583620,824355728468820589,971274968878621869,1097472862137834785,1008751293071137057,238059899790865700,47799],[247426272463186355,648337495871716019,395736090142117151,335916942285597539,865810561900726728,749383479887037191,201169068686561672,512702381934860178,639721650297704193,137800829],[1021302590352567016,434647957198362034,872302008790393138,375711039872242588,1106061675432757901,790442770196373327,1093337050299719243,124156239869058011,1225740047488],[807563716946195175,340525877239251402,943267357434414377,732744109864050729,137052163318659331,1031913142884890961,33341724979473404,290874439465806327,1143621271737378011,364],[211981546480305717,757306553674540439,865899232453752718,103279487793043458,417596771204214443,362032469162944800,566711165725605254,43278776729664146,112559905228216863,7350897972],[392017637501935797,1096658788858215980,309603829231733571,384251863305770560,1100139569854628856,325653401550663440,675892420729018829,50415281139954058,1034941201621160810,317851990900766159,911419140377866188,1015204870085702243,569146577664680994,28135],[1048955345425847509,60217350803909282,546266485006929635,849393190548907966,572621895566776594,351205347152880032,979087253263505297,101608803200936223,810160120090229676,370458898773202053,852338984429193104,791072944801479920,365272292685],[88309954250166015,657765920313555133,1046376761241563853,758238514083249100,514508711267900043,82641599555886140,518745106948706645,453742493442473636,506170780913061103,694475195776632156,56979229234],[840734320787448007,414872732182050202,97237675179078592,216727368741820805,573435818836479049,957326076072693215,251033678098932974,195451361737558215,871200124731215233,1040802986686790172,566134208016914956,151340069],[877351101887842913,578445593403200886,247475360270563532,1035445111542639236,819033429922859983,886602802711857921,487963851481703921,1078126777203505461,836691255991397852,772055927580890683,7121896156],[290006968877040684,1143887478544386790,580582919147539190,108897294235508611,946111495557804461,1075371380787676445,533941930847773636,814758366078929066,105227475862953740,1020699912562590732,821707560130237275,171783479],[1033540578047546745,1123657304568927037,569449346460766086,956257222826879138,346810351911586357,724357179234056167,95235162385747246,1140382082976330353,219727981158133080,63661],[266049467162484454,677685593536702421,464413460006101977,488503688786671886,261304964033865708,807223283168959680,533714569380128067,625807641269652840,890113648098901039,901443959900738668,474],[1139018461021766173,411256164710531397,1076738645517292715,721095691162559195,804433491677946451,284869927165411502,725297205286135758,23215100617963394,324718041540413077,983558087250117490,201276770656298971,2019489350043714,1019503989634975565,372888889],[498208127611946814,534366611711270234,1045223401094952230,41092866403706990,989105757090067958,382093612050078155,917957282676926983,747649679739955939,643763508302661599,452743],[233973280264130068,590822837055715031,713857623886624466,458206722055455711,688450070317808575,325558306912121354,3611411866624378,7269617091414772,1494],[976642592914875563,569596784084537468,1064146211479409083,1025157195541016859,350663861534472294,666731453636797348,442817200040828102,402426619183373853,1083216042802075230,695969460783694609,125266410281095180,20387591660],[995413772194146807,883548328069951447,914686793141114413,656000357219331390,821008100301655396,722103065664986997,817346080068385447,858916490135202068,1102582664546794960,177654499396493889,854589145549763507],[13284788739918442,266949033065924313,924332390389011114,191322613997342357,21725730166640477,700242089819186786,1050034424070549729,676239882835026405,267410564747696483,164390748369598063,922606698166167344,49823364],[437458778112803995,60750532999743778,1120541700411075598,69580998931318173,602456279526226269,855721495970855340,55719114085306122,31024794632868269,259210173620853377,493578343431135079,7475792895936239,561099298775388950,1070551072495810388,257474490609478923,30643],[733719698420623683,903365512678322351,614610412368206438,318511711723362731,1000543152873081694,79975016777508950,1129177929215377142,321792663075051678,496160353181026861,1102038748834720964,26162],[1017194233554053932,585466630576172401,771657736098449383,1006243249808077941,578251589082847331,393557666707128672,472381289120205905,173934747894358610,4202063201054],[758208575496717116,118911276834450794,64289377198432578,3049099703122632,170981595341563331,302205558238721664,388054377300709551,394253297422956640,738491653189006834,856318041984914919,206185207785]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C4 : Array (List Nat) := #[[147491513125610921,442819540591110677,406344250013697534,714797147300049847,832860592821406877,784708420859082743,30825106910571176,266013020038444017,788875787665656241,380844076197],[155615532280086944,535401389465114046,970313561197552632,525355661774354260,230058899037944137,222008429054657763,565428304850116575,441041443815592130,53399309815],[391292989854126806,817191827783493463,875305535187244210,174350735354647630,369818187805225884,362894205830904833,769782463725325032,602874845758581105,486116370924814885,1103882679399560146,89356355566180379,235],[900340551956916210,428180646555297022,101025092892356057,581375299251283304,165664564245458338,227290500366935177,1049516984821502277,676137263699226405,204026227469043923,1080447773212462573,889260726075883570,905794334765625306,717195707898396228,412567309410704748,78790599],[731890976305761494,685745428602207843,281210737006775677,1002482188495103618,1129971783704138402,411945300316066021,26281493152203474,785425692750356599,709908950403451109,794971965175563998,1152075207989803315,467797428081542552,4502051885209929],[777251790202327065,538713978727296371,959071649982150333,1148138104834944960,1132526345746635878,668252834668481893,540414995484541641,813357340169729436,76989073474790209,614406814312180553,1136],[802511273775222570,1134147181733200304,963234078021930319,700608728494340964,673063045912816298,33682059786134742,36196014072448735,617854173185045368,681350089786984515,7],[11593010058231730,601481983031460867,636395252980548413,312594388624544008,322145252163267678,881963820437676629,27121696455162978,298895652288172056,527725935881037187,438977353743320686,207922686511447280,966335012511927368,1148323488580980254,454408764076239729,4985],[834219488072380867,1143085876484094807,662273940867328291,196698141331672312,444020749078885811,502891791358102981,513368871939281771,934711046803941390,40557],[1135659140464153084,316059393930750982,173775660724371818,182174002496329079,335372631847131038,501649972925225979,1085924780841470527,443348879713305130,334974597550798641,1121421072253437340,607935956725315054,881958926475051380,636967204508341666,380336991816180260,57],[896910935576923305,279864986832496914,527346853836864700,436892940675161515,1094068856523522226,290479096872745652,134331064167145789,716083669809842460,423258583955185649,708634133085885910,1035998133053979672,695240011374120874,6813],[315998749325182172,297288943662592803,325288206576280438,294860773417219113,186493334241109721,397842757994990464,64049787664902311,181638456207173749,610050742013209997,71250544164832141,950473783408325083,1024061937369595652,747625585333828688],[900728674439592036,1070673094113667587,214113619254328372,812305998970269205,149900870405374217,473420007427785828,554980911054719551,623338593419085285,170725038940674558,275614734372902773,552360889020159188,72409289025417618],[967980969167883340,1129573046104585424,718005503699976672,36531474453872070,795006269288358191,363013141246059431,1032123232829881716,1094471483948664700,768111781241182330,1043590275780411870,52815311101955677,481449190899601719,90175268077912],[953826397538582977,602939037220692146,520313000794563176,569852163074032112,629667897858863017,935063651703483089,288576492032786492,837972258550878342,463481991844092996,711863363182184361,274186118176614833,56910],[640757392197505310,752530797578880100,359180782426816390,689556865291919328,96270430866118498,1099032223047259456,33291628248346700,1031861164015289058,267658418870644790,58965142238578958,67764564369],[515002796152827763,628715564809580630,737071467582718892,1102169360302603448,540975979761963586,950754041634420652,311720566294228742,471833631791175499,541765152527633769,5039011762],[921127897430271372,629177133096229183,701641410907294484,503324036460613960,293022112824502415,789316914216449535,303022626873938283,773651029491121548,127416737020659],[192251619281798799,611353601103609173,559582436746049660,547256461048344230,624524054043268034,201352289350891384,521860720319541367,994617453319843789,862629138645837874,771012479413356182,6777],[244626694514903127,606758459202028363,309841188724590754,1009751889287707835,384869247371301111,165186305912090583,1027958218713793328,644620438350056084,987047378639169654,833136089748853273,920099913975100532,103852073863740966,940957709569526351,1633957],[744733086599849924,825753277474606493,1060820344548935,540948777848316072,840764375127440195,13283046927398613,593518340883783383,744648164790005505,1037841479370061559,1070293629323891432,1065241251464905992,262913311340728],[232145564255535953,937216733052897851,611350063227001575,250534516021737847,1002747813647316271,773770754644370320,908462274303793896,658593894099098835,881852097810507015,1],[731267765639941449,594973209510384820,73977520652982231,567719672303524994,180963230011410020,754901783284873033,366841415632243384,303702498410508707,125421975534005813,599839775418576638,664012960439654662,1132224959038868988,229],[395013130145013862,1042099979913660966,1024288554473570309,255767487643077503,599981757824198252,1116609978598203822,1006783633507092367,496524048461038410,1079109244110290615,457952823402550636,309937]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C5 : Array (List Nat) := #[[661909692201234380,417331541120194017,473681796665927307,876578318165346254,894779971032867553,951954540244552092,822546405658447763,828536899172705949,1146181819731133220,870406708373343816,973597516628464690,19338307965],[800048309386731820,856133407968811417,935098372995286487,685257866248326173,754425382520443825,758730916946513480,922757822513402995,70192473376656875,57400670191997700,659528185783498124,13382167806],[1093654188910471921,309417031955177428,360942419815875570,518547492853419222,580055805999697289,687820044369948710,6070627925687449,960054868301445389,454861398222319154,270644055811987110,828722500066335619],[458250768140259812,506433276681484239,1132679321682286149,677451840340341297,295774959976884665,1123770487232148782,490381287579440113,529704105961038678,649643728104676266,286273158648728223,670526633804],[894121254852586021,325289239486305239,607964330481519368,774780401567878375,1013213263026885355,431307104521552688,547786860681081921,410069286172286782,566077184235447443,448],[817372573471064887,510834285627818413,1115618412356735268,208541604819880484,1126367142409437337,609687711802700068,803569115956160908,617204668125821366,82979164215],[864096459427229114,153907401263264037,1069379245093819232,218947149732363691,780824038612046553,418459326188012967,256698185100615523,306520844490328226,1046363257054407195,415965007860600657,118574837809907363],[605223972201837275,372013118445593381,168073654126290311,1076164369594707233,209343955267780479,28584326236169766,368461428775867026,786511839690745759,1151637202918154397,4509360],[905994889777501816,636415769189991448,1030184861651018617,449042352223443227,625251191457228669,817389821397121322,886351434780725705,891366420112714598,527297815553675087,410596096918197986,155],[275480822557499689,997831055011570917,249070567250493178,187689096740778836,4504196337516682,672376851285405462,744284991214754017,357330576412679365,1090806282829314291,602805701102472574,493464067692485146,181227908575],[738534540541593338,234463037064274008,655710007243523733,352788419681102694,431837232718947992,474102285906553022,791838384374614396,390394404445433788,319400774331347074,115140448376656],[141042106763108494,532322278944145770,158064986433366092,996754408571619099,183914267164261154,914792064257587826,93484281183310856,384706409305358624,172452871035802796,737513674214743394,92703487770795723,544073721109122214,937596],[1098393111583252844,268058104056172131,1059601715240497207,540353420863070637,82824417482586439,812322311059646704,442563865655423833,105950080645320326,134194336434605109,701322188957016250,408],[378204025553082575,514812036662808163,648429575589459272,324891969935949500,1111445341406144618,999708342437969833,101837516252313061,658358271876381243,354112945076921883,447643105889341700,105393012738469168,792053971885076472,732457071170263747,1182],[298417108136725870,861415982831781581,17758348596377902,1093994789290518421,275498642002180237,281615879990203350,258081798830399066,1070684193271424979,566055993044399121,371035699157424438,165027890135341281,3177],[776320745383752868,314075532605804586,526959963245144657,300797357981809706,947212564489093868,804464014121644650,651626916355601751,176820306574042735,1114590527703118533,325926309841547466,31619],[770984677787060747,140202328089885756,1003242172556043281,909863261512014081,71352480589824340,822310858159214714,233801872389093314,335057795921350753,221325113679863330,7],[763625338849550983,229900098395152068,447079446705459624,93807170945272694,950747887512875231,371572854253729410,671191414506304804,1089257438463226005,970112419171873424,829579101059929366,23852261457037886,344307210],[620741319367589838,88527183970891312,739658840445430739,1002253085064073466,558112164142670648,659771223415945326,874723016534547742,1071861158391357799,321664396503879307,860070497983804560,1188022094997],[848563060307296906,191062855457804952,1078554972363946027,326658219383657970,401897419151827913,280306184912429920,353389186440996393,816120966465227292,475731944513822612,1030917723383748143,1046046338454983190,981871234571571761],[764453485795858645,836585474708059154,783738152034409937,616740470640216630,584085457262368334,253230209143772806,148156306890546779,766499092588008310,983823186599909781,45550762066232867,368439885117708727,268491273002901819,347339778683029623,1081653556407605324,11837204320146609,936348230488099060,186280535240191886,1353391484],[942698143366707172,119729449898870191,511449875736286881,893080773514821676,516348084542337445,661956727657834924,1029433234401730583,778080699337329051,3397325522915],[447960498007753598,532676344822569969,674870243707954398,217242527487000537,213382176431472794,128564483184790477,744570817213778907,745656222685086746,1117458734321937648,31603800050587395],[1047993586950180375,1072586612050660423,1013129525519105982,643915613675738906,58543355598931356,702694556844492209,659709945011736252,336185865423701677,891797328412312187,325886448896884660,117547]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C6 : Array (List Nat) := #[[288349680742396014,951904008311475711,283276346571997300,991868719412282285,500550324712468133,750835041074577285,538552786034617481,385872297486529160,26449050392416360],[662539628709579683,658896631602139952,731910878371114450,205351994888759006,529236655122289627,1144294319705102542,4965790425621507,470765160116473904,1132324671148565],[686207852621771300,325938443486228267,811149343311147398,1100934545044061934,270412700893360911,142616847751357464,1095490406512031138,733151563467071444,178893989975215930,49],[673208273237148744,217729424634828636,77932620510567858,714358748141846730,464135057658439330,723241815597304681,837356458012428708,519368167849145696,498168367061498108,1041319913750932248,391462047397531146,638951979003846982,1084409156772057183,8208944275258171,6809349],[547378304684203538,787291405206268098,420563360781818924,870459561396660148,496963419928094170,1130697651691882647,444159356993263686,482644149685670458,385726236951324858,1046802309993219943,73065169661145357,1617158505],[983705677593782771,162797867952060689,951937065955074822,90052523333803505,156683919401605775,891896954428034831,406299837911894105,922044741335371208,887738066914300365,1095349578554060193,5951],[52265962717438686,668589321055421125,394616266876554785,811183202579166915,507107298747768308,1069415794995026497,103892523027107137,66065418728764728,505381671976426074,681308655683804561,603224137395239795,952982543589947640,1878508861056131],[55451373482144454,664620596318357224,39948386284438734,55972372798736872,1085724326912841750,625863700783694663,90131448035365182,86813236227395832,802816242039428235,20518995826],[280673669221781230,495224175041504132,1045350104158400573,1128199992889295716,958581859261545099,161470484026746454,484784180238087868,207099448062641228,138727827924404951,421602014993555812,642308257212039008,18863059662050312,1],[978046937371403607,188013649907085993,912907610395624556,325042393852510514,1011500667929851498,673990350823368131,819073757087187389,755343079601434759,373460769172372983,54007483229902991,686293405545899782,37860713929863569,547217596424079643,14847],[353001434221441940,1043426765722417483,631969917538569468,749398100620822828,322837824068908632,527905200593819107,548099570801536262,967980780901643932,424080435269508947,694079],[381442553185460500,619186280676131265,1125360075584679318,526245757001836607,620815749100940923,715071606621698530,787449569347530649,368614991740125668,784993998277509873,524411135731223626,2276650],[980863178865881452,226652257313495255,497974820739834062,393296462004214327,176804822328694255,23635306952539030,220040622703804143,26275362908472752,798318569717404869,119654621319],[855715228148737711,988390158474426945,28327689205753280,6018824099617598,143423269249421086,14189729695709533,140834050872237702,928274560793700022,595423579405363986,1029548569067748999,1079230918744459929,44174729256418003,576927830316210863,187725040545465901,348300449977424191,2],[679668066880711972,677349704234023460,378746274547699934,995282989140328844,588084906446641437,1140651980942980128,621118424332687141,754254626345648825,544057709752386233,422873667523804363,27706868313970338],[163952931437713636,37928551977057714,342484278365594779,408339056587419549,529218160177513068,1059554386978661478,1115719190177185834,333854165546586892,1082192638517137952,510217732209850778,910108508148237595,2005060121833],[166613614767000156,119689056118441294,156361000876784305,192245349459305083,233572607391788669,744205228872138134,206693681140057221,451537817703602083,1035755783081489414,431397243843224622,8675742144229],[413081124180014340,366449192087280923,776538854666668282,65132800812884808,206127904096618506,681782041630295183,1058123869319664936,823616042381508177,912409371676697953,234693680715945934,86262],[467821524063053572,821270979642955068,748292330946573048,673606993201086904,668770054086625238,1037548771240014295,579912010214465734,1149804587105971461,763757871200855678,306382673511106017,4930300399],[268103957984456679,234045327818965902,872074375456978560,919392173480800200,883795328815591284,195411802045757223,653275374990118080,709225169082526623,477102973985176118,747487684353080069,820248104381713613,6182355085],[445637175016583254,1002612642597170753,1044902011573297222,944535584045215260,890943585899641287,1121208243268833084,291664963690874282,288916281809660596,756469768708455353,97376155409220222,980487406847803970,791121383183650638,1007863170962882035,56235676501627],[422852732352127630,867504092490638701,410786015546517125,946049140106952247,51484396489397843,611155109040311730,1138015609612934637,604086061969983190,996750687598775229,28339929092017784],[876304459021665221,513024549782707565,458948787637726,453528503384364408,41207835066268238,429284227978585652,767679590201788582,875476087223061907,807698446836101439,171037990747320965,5784],[988966745426825914,313591876757997219,594916870480987769,582374353749155761,845632539180584717,602265360369025071,604293720686327138,923977336855771087,919738263214177600,632178408263084545,987593703749018374,725045032123008143,413663026374219615,417665458]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C7 : Array (List Nat) := #[[556867618174406595,348427830963017487,604702155973737067,909965211836683018,72589963293860133,515925397103216815,1144730719219801027,1029599600223279905,549293382029652209,715856169991998195,943179873897016461,222070833965125333,1003035223699739504,4917716],[373431052420391743,211469825771416573,1127974777017283602,106592979937107673,554014010158490412,682903169394191921,351409743349919851,969527747245977689,877534459226533511,3245],[86081781182992748,117099379658812521,596108008278656397,1079912948265783414,534001194691135699,162015216491812503,138404540768001804,1068564539605444132,722540658227678061,423037870251895697,42],[363577395740606385,642640618137868963,1027322509019290706,542017930624012694,711368897559237822,868492109320335648,1080396625686038529,1085820699011298709,1125834771231885365,208472609406332829,51253742636923],[64924533031785062,930747038454906103,853564812721356502,588636512816106656,91565031676948933,640597570647089706,778345198555710303,832413519741503283,365434730762030618,1134443099846237617,16378],[636539467675970281,506127513042812740,379910758245220966,490047200412437220,599893349510121883,222580574187285609,83706022132969514,893581484490725917,595008116540738938,347456523286010823,25232554896970],[638775507078106985,1077365670741666989,42210765813839931,1069914715202095132,959351859524921746,932593774174987459,956530326633869125,759357641156446893,151528251287519139,355010707436859121,573021455401738239,463977810695018649,33322386],[119536035780226571,518167951503948433,234632260680099056,416237414263031388,963880845274679107,711628500863760905,810392618677867956,430795681435156150,749855021967641464,2729],[692045324682453373,553885908596941742,838841952531823766,671499461558620929,421551903013088147,19306381322949618,262558598873394784,269736341252231439,1079335829145630970,151329867828965603,18],[1130671544397202383,838382808642553439,290152532494494617,571184153628293710,163046477758610702,666341752869630362,950386023473895465,758397039037938230,906027587386358893,772224653682138275,463122701955067069,1084178690903551286,1562257815923],[199859666470506902,1032641686420077835,628919538757831976,73910536302047759,818863314799193546,1061999630597513746,330258515246769186,269750902961993031,348314113051888087,756843173515018601,1025779783136404991,964214744575289421,198595208098175],[265355632905912052,963770773576396873,212265055510493053,388089550106759025,1081581023330755429,161673121075224533,1009180586216114620,1143628827855973747,1003582596419529370,1109863304891274683,823806530924701930,978266704575776739,993348939565486394,561350384736048906,341234491794454291,91693969892119498,20819893038499],[451323517392273260,877604790389844996,675150108331825094,143746064677903090,787302868930350138,958824410839002651,306566082555744933,101749483135808096,1525477],[423733096630063264,482204216674324094,599745808077831349,703098109092574637,735076638304518032,394011812028330599,824567572254397808,1031166215999924222,611320701003344500,502550320732146088,7753459],[69407327541969452,708729104499936183,322002690414035014,1078779839313759104,1053007244340060263,537189781999433791,681020348883068461,140739204073284589,1034258360656975243,244976963268795785,896172686734306237,187582966313848501],[980380777334882212,150764950491658121,1152366326283596190,136920721653095877,911988121374674173,70602448650462083,862485673234976682,611086225830087757,830329252831821830,539844757041508253,948469160226277534,270282915785718190,140051903694234346,300428460063208205,844614818277959055,987095902160234946,71048],[444676229258608990,891232272473700135,469992448359635466,271976663444087302,845767943090343326,83860258757714651,153591554704876118,722914977815251207,37],[679629030351930243,161715861691432853,853343545420406826,689012475421534096,952841825237255848,449448987363423301,208489901959767622,1041816146923825012,95901412872696774,1216],[1026579890874897819,692307861188525385,1023296645114262911,532097752359657245,231048826034705076,64675174595779572,735650013561906412,950634042041564631,24443015097631],[797450278332535831,1009879550413915794,175033148918194529,641269346567718279,949284331906153986,408286695535681297,248944878492189934,627166056616602449,710842473350725420,476148999892154980,787609194954395214,308420825191592933,2825672495],[749334021039180291,1113809958821295541,629072116746863005,154165504911439282,859316211638065067,1000924082952387696,365751135024514412,410660611051512471,392884538289480295,84830905199127025,90408407039753781,29],[162070373053081812,279753585177630564,9064127823924036,1081771315279655053,866784358853786946,767867018612504154,74538760112868745,931969836656435847,795757744477373582,299352672584742109,787635752192605493,1045714982445824237,207],[1121529033472051621,696796884292317117,599512828430770177,866596303848774939,798002796961415338,756379166577706433,742632457240990342,772901201236076283,429667040498206827,2],[970415271374938176,889860703139963823,188706179259268085,938918877124220015,919201042894014644,736297107946129262,129095168055050029,72279480572487525,1064756334828661929,214799618898940844,577892909945187747,1066714016934419068,452689690609267576,452245362517597148,106651745667707186,3491481798247597]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C8 : Array (List Nat) := #[[20104668588677266,424508399063890091,652731347204977573,377699906135262550,486470720819460336,82017123813263847,640190705019604278,707456740579933415,1074027483773946801,289476402],[97718485162978670,330042488966900051,775079274480319114,213040823045140143,214595360559316372,1056176420979445041,893850739926853772,381168066893843184,436387658042120313,780500263246419213,903104098480106857,170604790075],[156789379601572119,426327892398629788,25541629738656161,74412037343350065,327131971006457486,826514585058500959,363390722019440572,402374352249599275,856939847840654850,219128101129523729,170622755576517],[602589710197831045,954618408879360597,817993278534906806,489884235577950540,64562675384793352,110231411371551927,58403074145619466,196305143615994998,256811413853896280,765946781231648307,588662704111750243,3313],[191981054686155929,276584207008710716,375724390248555036,491574186029347955,26709142651402756,13891754842775036,379452667052238625,704557433665861786,79429565813938731,577021937707014472,1118889132351562479,611755019174009388,82684489678],[300931703428115273,568870265737736005,36038327497135778,25515283101262979,337258970625171162,617004042527922389,456732047453849525,459771224958864507,126349135423040955,619088609325369237,25],[630970702798258161,1013423055761050309,854074997709099660,458849657079944182,123751108026813840,585184020898279360,1144554079445751463,962954830787055498,524586767186321981,337810054768311904,37289575],[186190690823868623,225270696782762123,519928147399474144,1105111428861681671,594806674596695200,934198483757784529,820968348658846596,144875599293543770,921315323616865855,11122190130556923],[991971527104233840,766425123371935663,793441232324932328,1026964842974009908,706978438025336482,417957779559143748,603922788585508592,924426768658440056,827619168863884950,541586166408052570,97413602919169293,10459794352],[774038684543594704,641757288679306774,22863525167032579,638125805688697779,964215977211434860,863270005304657077,749119719694967280,44815705588731104,800274029948689051,156968618371462383,8],[881089257136320554,55118822957789687,814157756148202473,888249336676521975,579082007507466486,890734202664440571,338392936299932543,154103931243751164,17262100682014750],[65882711486078872,856785552262883737,18891374761699968,360196110251857988,840216578903877597,1104838563191576734,395354144068532296,415964019510236892,933689429356324352,960766875375917884,1135935956960220877,703727277537364396,4794],[511397724371424369,683345906862960134,119598339754536192,691660001368877341,108918640773712826,1056216248530125993,1092318109168658593,862313774463857211,429279393605905122,294076250649622558,1168974],[9181327200242999,959367761366723513,1041480322702485955,637648233225595212,425815937345472894,204034640275639313,759307820120954516,96784813719023217,320157203500402225,464062561403739653,904469619789876612,990666925],[64689990446392202,1146904168880742098,307181417365370551,841328484921914382,768684991014786974,295246673390769890,55350349245731799,1041771222238455496,355900906352802834,26735458995450894,188388573204713209,1009064262050731495,480467375862502429,597679526949538213,553839487052422742,473112],[495371740307387728,922400370927601407,1090640330243230640,128163478332021217,218044456718896604,785962631100594364,446604119115935231,790693643580398763,688736008329029901,783583681709199988,600666593190641332,65747889245680825],[462352558542091865,245865744508106245,525933116297011123,1123433025649797974,885064858539980544,1032148285691709841,945823401304620509,429179359174376447,325428703333354444,187759201068453],[570385749177825257,377366824033610427,486960931374925297,642447180116294672,859509295137073191,1145494219751060568,87853684530935731,827704820894656497,798209075927276750,734327124880362904,224757629735756551,19217392],[390569741558600705,281646623493700628,121097050674062545,475953520526249322,98985812126562602,677267415469067171,323223746059023778,454520151235402015,859740555632932484,852288470489283155,309311179808989096,863289923545750007,938],[644295989425366070,798203605883883221,712234728438157428,254828304863075540,67093375206278862,1138244416567089771,859142254910236679,697706954247508436,926897479844533706,976588598539167329,878271466476104266,695298450286329936,812316201848087261,894981],[1054119648547487606,725265356462649982,620711215863356530,738423999797765940,1095556448412405117,1127247179989875187,452036259084385498,423655091006982058,1300],[102418357034823236,710731993735056254,401215406979014397,781701350244156422,163421768955716617,1033044948588477965,329715555402632818,183821502671266762,4178],[63479959925607439,629015637968460548,626255519781772905,456169396472073269,965494380710826357,879350265666749071,255563598098388068,613954750640454524,1106083440076534580,304864706615981909,807617209544059093,1050626294970074284,15],[154738954878803522,1070235176526745083,376254945127041525,596195932462258801,473320923790354461,330439540134112478,207229764457023741,618846294803778723,385898313557506141,31366232397]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C9 : Array (List Nat) := #[[992692378481303910,477272108525566553,180329991322208269,945325990248065539,195170147171159154,636362356090343030,833570555381773024,282587086353557149,1081682153339449088,846848014180],[652949063618081796,645719254392216525,748935196988355611,465453288940375237,341814794275809555,15577358307634251,718697391900439498,257841267942984712,979527436439982398,59587208772793586,1],[581419894160629779,640794432238738657,583221866865865507,557520346673748991,606661629284580445,23851431099458390,656848970020229608,733947601859304129,122568878503947922],[618889146000799365,769861331526494042,715442620088547181,941850887142535655,604929355688209735,359475826714000377,881977778266854616,1086982558268193232,727812022543514384,618159945317835801,561600852386473731,258995511962294609,346124279325217676,188123248082566941],[1038381727410189376,1094282268873038195,117208776122963365,653031957938978777,465665966282975988,213842117097694099,280231003805649170,946255640361260549,827399863944573899,15188626176341755,163232768346331111,403470512527419164,3393012918],[892110782838320087,474085756870975240,225214505765840893,161945039822157639,43700250563261073,49947089194195401,164770948536054803,864331212567451574,477982977972834789,147748548886551506,1082777874021416154,158124096208855729,34058961],[1086196014367657463,1082317405785195057,302149637982602054,988565563967456426,929287708894079948,142477722568955710,21207828686951543,600245914009312845,819458508159068393,1],[549983262713260732,217979136085295114,417585700537005360,570099501433699225,194653118071792554,518596189770730435,653863883053891070,547879799327796848,645617003092975441,329500517640793170,95348938737839011,621957075933562672,11],[542492054685561147,1139322849359496565,984229381270373593,314862797444969360,955950394268534874,779377750093799479,237745714876664710,129672280577027066,422615218987770030,263613489937961725,1017923851807954773,466902554969932672,1],[177421176654111649,237086580080155041,213049217237133064,1025529718784739705,589169050827812241,254671773558145959,1124522190158716602,53584052634390085,488128623142652801,283548374179],[1039869458197825939,516164355905765435,383136480873169210,1062752361688371086,615210282406293800,199388174382791723,623858651266032083,1057841800982113312,80504379401344077,286995570462],[393846246441042337,505349314704905796,390016159834451667,928789206030278113,1141558416254287370,528422374473251179,438119385585306235,611184685417214346,771312388307354389,189356707676345538,1107126696],[754176895727848103,171405990262374656,243854333358938863,319150389872259397,244315637971894365,771333185886903845,271636192979698085,533210536058657289,635967],[129355250350961116,763803556325097899,774625836000999635,958083195901845451,862712584209637000,99764078123645516,263791480387113401,535379959306827651,353020380306073070,716980422806508152,387500987745589843,23361151],[156491745245513483,715936214293640403,143193444530600943,760061305677696832,156597455195174185,178066235696505518,222433692849265004,473513112192603442,538820168192933111,1291050708],[835487470665228003,52833788612508980,69339509000048063,160203272407442273,1121312820542421724,570674058905087327,1126080340370205860,735419985073895997,886254066614153509,249546],[476945871739961630,334771443122850791,1013481789568004319,302168621190171686,875142962932118654,792678483077517210,680211575362864125,283027894489174019,1100181202318783635,3],[317336239118372965,814440633825859369,1111536643292338240,983972496098412068,186329232858046300,653911592199062644,396936446739575399,280408733939651931,332542929578845032,29816485218740661,22593],[967482566522513100,838813295838192527,239264712024526484,169042926840624906,90423203416808784,55917196538357038,1044300551860030702,142503773790833115,1022662978386989124,895],[479482144702260462,20166568089070757,344445781820480803,398984769331040698,632296426175931179,576205452940555803,1080301902390434643,98067004429373924,673780013000745378,1056691812130100395,299356],[676494182628688885,980695495206133930,654641088378224105,734790854650760601,187965391535836425,69762650623149978,184912768992596283,641223223473556931,677441624395111826,976527749618144157,161130536843],[310915537330348770,522815360479650556,59718374628441668,1123816219370166711,353477857655520717,768192204208398478,334545641695781212,1078709137414035226,308694808338126682,273689983646247463,1560149],[964855087620337818,568265427222772579,152506433142738188,926258884018814895,698644184235101386,1003044466253824996,129108749679158246,602307840847186722,411715065479256916,214262],[327552295492485383,58707661734200884,413916897470204547,808578729645971806,920314121952874710,48120228277596873,203228259418257578,1150532610811511494,73211240954153245,16761196288161855,579026185119583158,583494832071516359,713680256372882584,7326038461]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C10 : Array (List Nat) := #[[684148055202013020,691215693215986833,1107387643768963618,184787928047264327,113448572236061187,472192527917835348,742436677404098130,570793377874120285,475295643128466342,704314475623055415,1148590924],[329486076329870112,439051144778333693,416345731034795842,977602197310547766,932790647954372920,1142839440335035447,28004874598395799,705424796614719714,564288586343046644,69619610117873879,939444339667607879,117390521],[44169528311197900,829900030698404680,120200666421697139,550627160118136037,316883045889333615,523334736817922009,1092713962550022607,1025369081045819303,218247507790006315,825259630015236758,950651075366112779,716998332952800731,5],[803213827769700097,753350970251588255,1115715598637840193,570342976951078397,826831117408892317,23122654497750040,379938747166700742,441028070130976729,214049775886174568,34396669937067029,945109258327824],[429431045158479851,171542192972608705,599586094194778823,799845199500849330,394211473338588245,782862248574917991,700138876272431605,50004074198037597,273131258489563411,838814297706514726,420941773904617532,2613144],[316331731913542665,129704486830212351,1037827985063674268,144508121635093112,802428072649317630,624807533271488740,41636324633400214,322659424729277007,939592537898082525,552497614],[131204584990615605,835201415046568826,962569642311912447,294177644443046270,518275949458607534,948969736147337413,574921926795654588,914173622221521372,944778484412275911,550233565813428778,102077],[1042778832593138676,1009774746496144700,1003825916185668778,874180573250348130,555226969540118634,816657820466217380,6687450230792610,760082631499830484,495878909007835167,734906898091881031,1525144838],[947443512458789434,928448737227787882,539213000156285069,441215340275275334,10995990661781825,1073425358383319239,1108220924090401706,254318260341421960,741999692867128765,1875401361920611],[1029497569916395352,933931661093210417,434250328871078547,152051520761328468,1114476494059643022,739131757538181108,452944664060888674,552136300406790649,873204513226463444,149521568],[885606435175053422,169275573709919905,1050240885374837126,550871443284553262,200525311366511413,823595793817510769,199358977574771431,494919894232777351,16842885084200324,1112196588400774497,7273724007826936,309994189704770648,480881729590229340,34847920191374838,2154],[161975279726002771,377698512018468725,99266936312565925,727749760747862278,170151066492046051,766891651267517622,844448291002691321,155986774987639820,327582170939056734,709401243337953911,106037993383405559,1],[124372570394635100,953451767485216372,1107927460071885834,996864488566254641,619870094373678062,48016447832336526,413289679156944483,535919156880143854,795830777618702130,107443661020919382,1005919431],[829694918432367359,787298407740977583,545412709005661637,789441030115113780,327439452713755786,809766518995262707,752251443767552431,71636078019594438,32396860057888603,209766582965748797,749518528398940787,53297],[929994295744474044,913476801469311753,343813610888477064,652985397645519959,70406443194957616,240597349798267347,1018300548958445843,406160984552331253,77841],[1065907467680435778,910625702678082795,848436940951064116,162125162024148579,254055351002443976,170659513038444381,206035918431715918,494022266677927352,159927401279491719,811298172182],[498098923284710933,720572550229323518,808394659838205702,740298943820626037,83644600989948080,462472871873534247,872256636805887426,1150201189563457908,1004163922591009667,195430917373141],[375331451469237264,365380079414709749,831376935523787662,59108893948065684,400856334745376217,367065257406342571,823183081491190425,358752009382102406,1076205520338832534,551630309186550277,1344942],[897235261178817844,239335026541132117,924826323328553634,853056450059457848,371263668297875463,922474960277718656,469691685707953873,736186605287615999,108256556598260972,114],[296992333089567298,702773779896025876,935300117640216728,207398692509814212,318155226868152575,675233978262074260,221599769576483393,298649364028124152,731228484056226957,231738897253547125,2498758667670],[868132541433643557,272601514685057091,918004301151140905,971581785722333948,631400318830498553,9870316400803009,78961430750777515,76341532872235548,1114438915805476169,1083524336266506296,21563292],[701835978312300638,813481092039849531,933939755103904416,342288729128408668,1059554794111460783,363493448877421951,596705968856377291,54109133385570647,709999959359932672,108209763051991002,921377752195444477,262504920669],[753093510735872547,1148863932921535265,615928501158730696,720553203317801661,345046392234303032,392193885805901010,769728943426686986,324330312204038521,29526455091786201],[515711100567247718,880487809869895182,828086677539925901,610209498093375578,336531934364229233,25967426968861379,66612348763908315,797534340708276191,335107596776309514,386771655169932427,754174124030013253,486219499952679201,250885302169304812,103007179093240]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C11 : Array (List Nat) := #[[820454913895735455,87089582517895260,783596285007336929,889049522379674697,159906406813959236,791964983721767301,625295038219880712,973895451825427433,682838518395927031,221030108274096014,770246527231745439,135851126],[873298753347196971,1092637262697679255,494821160735151239,1132787412220419679,313267663292991842,424417870399196338,1080260383810384620,311414060601554028,3244154242000966,1096473209006764502,972024417848587283,1070861961048039251,389354942],[96963022198522871,623702280918296091,307646549828475757,319537111161415610,1000726274508026085,471720268183001419,544177678053775775,1067431506677654144,806851575228693819,730318576559097321,635360906313636568,7],[236710251730708117,443606211603969416,1060960087722812922,1046529637650585820,1117305123565290364,1064054264416690430,312621311604569290,937855383683991010,484059530212120911,2927746851511781],[1086949861556547597,602313889966837276,427517877818714004,1149516141211972272,1032732761471537844,788358232672021230,39081749924091607,292147286486292515,167153259198607307,24510],[523180574373856413,668743807317363677,267368104915590020,230627079869584471,351547048999375675,650024100580415647,21821822889655488,230865015612446912,13053600616256997,827079672093803689,1084641893523704412],[158308182257930824,187542880656241350,502460770166362644,341584951486471430,792495061728819421,591898907995885471,175240901543965130,1123079810029192118,1101789646496678893,437632918889917844,909340619737300748,977461093659261175,6],[833166075618587875,561071706780745237,520397801908416941,1118187129491157558,39776394210589723,1030973075830093533,629072454475788968,1123136772083409205,505425565606203734,413049067845990942,66743580496587680,199750906431157444,18303],[1083219209224342304,1075114575094580411,934135927007765807,585549306120354482,218131559844616989,226063149435493072,596556073779365655,950376482107088711,805476909356133779,46644909792],[158018230091287043,533587070920900173,166812828789863312,748347731503289966,233090035198155549,396411693048682943,565124321080403939,790718410073032704,534404363788776148,438776327369831006,1427153],[1081513900657561479,85905685271867807,619437298796220375,939424619838635912,502618403077902006,1021924136096245546,898133767368976551,384616890046982059,157666260859157928,604989323240003927,77757811997],[246636192810824102,76682349059304421,777810191606347272,637371152329009467,203305404535317177,127276515341072175,880353880015058737,97283218055811316,310120257404366562,882181149962467831,264551284077206110,1106757868189208123,2257753250327],[349143537190410296,925432798923200034,377766232600322011,802102489232764311,378535685929153682,852663380218668246,377531988615371958,856894155492283299,1015004901235766506,601188270623404924,829809856479758249,28],[630662903439825387,92888026068105154,939592543616181602,87172286193754804,332751803803167048,839654079827926353,273136082722504996,314245868863609795,795688908155385279,715476126108573991,884875097939681930,37474307928],[873692626577222855,466029820903859614,660901470762822288,862450198710109120,195691236215054249,1101705450043948641,1081785026840876119,294310100376009356,1307077700661437],[436425841906386416,74503004322783531,906870837648222850,61802014949851064,510807151644374260,251266714284959173,242061671966576940,731579427608870677,55723088745730165,33748073471980102,746424909901923912,152483040436606829,382505029],[734451751564411650,218505648209947148,959614271185549895,266228466476168122,1097657360521051966,27555488517160626,1008533110517601417,799369521737747611,1072306311904146076,653207724463056837,381398048020418384,1120134521493490593,1044262695808869618,709225175],[376434226177526400,662167671843246599,488359565097030206,694020416679421385,457328344839135160,1064378032592816179,837529809200300547,98398046284329111,117304917266092251,1083838074654434613,937410786520896625,182470169],[400297284661318369,845601366860246491,149440302583560032,365767817779546480,977250822884255870,944943679107113556,703997049636373746,407023831079066145,281046025008028815,642600252853308857,639680461512127247,1059555],[702585420522357596,659060211727328914,1020055238379785805,749469364864161075,714238532975897915,55493508038497036,681935131549239212,316681345994250646,5],[718447865859715799,352523137898246196,1076094887330219207,267809100788235675,394598164600009546,331721183481703719,27300630014322939,587233299855119724,466554847755681241,632148337578992132,164164468318579532,982516046043404],[970532776733235042,734826130488064608,918560733992033985,833680535566386772,800884816084334521,82854533711132652,881050928445460916,118380133681466076,44294970843140218,1060339054374088467,9154],[1096268772575991902,710533925921005925,878257981375772666,777262417449327015,768217773148852754,158189845253593788,685550571588000925,375484388639219756,965023101676608648,148250308012020531,652244849594045584,1044],[604326884503626313,458581966542683363,1150031094459626512,109845585191861357,629081402504728608,795238975261974497,710958317278767896,422096643374532244,172311819251559715,235727017577228231,184853917563933090,400093228711176456,10615889461720463,97691360828897696,303967185907188093,8876076670044]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C12 : Array (List Nat) := #[[707777575815826428,465539198978720180,350948690838828727,832814033198616150,987062361494479150,638767036557596177,514889329529967095,1114509705705422687,397331205648921813,410364807291010854,329988838758895572,4604],[973708855824117317,429472942035793058,67941821015964422,516700058047064551,381706418520869247,124564265947872112,737144206337737871,361755599631672818,785873103851575566,21623754],[1058277518165501426,720185644735134289,811633200363101256,301872684748327802,452147682120284033,979448895625925742,842712389032575381,599275448966420417,1117275309825230237,1050866704893761860,1469960768852459],[107300295765958473,1062059094609502040,226187634033810642,373029405307562788,709023412509632754,634071954421528377,913591680886453701,954016014872202133,1140036284946170328,356927136897336993,324313763403],[31920345597790780,921163753699817376,978342645917457398,673520958126459115,549384388754127334,15617293687920502,266881366442496008,1118900770461028365,1039433029837589852,1080097165136213908,5],[1006516757179005122,157202679084006185,277854281574741148,36330954403721455,465508193949187922,11752480973843703,35233602023208087,586786308121063168,499006267657842721,843440478932401326,1039148840904982209,6247216214249],[235432814922294588,629995126851926101,403535431943733611,204544602906134478,15857627329096655,957361305498981847,217519901085544928,353532096474965446,323521972837303607,88781250297727788,816197755553777377,113531069480485990,541790432460740990,798777838596921911,1145757205],[527810087660078447,488547114045598457,96368150734323114,217497512973601164,874636620461205118,546178512285539548,1110781476274005854,380056473234017368,851781815381835438,885145063],[928472025855228237,209906750773398288,106694373876187099,713369402726985047,338636406436653957,534113546811017250,108926961565353220,225119139817519589,931774398053866321,351732943996807624,452849748453697447,795196349549578815,264342059550068417,227321018882750],[925137212304468249,899660234138874620,792952587867710815,175800719264396639,613906593622261174,1097447378774269358,665689916287489061,759029186350867107,1145889081799859026,164067439379090739,380490877956212324,928310443270793990,61365335033023],[429478079079690319,733811755363016388,392323954071998840,352320529157710738,252217458546937507,194656704116710820,587177518094354582,134809537026891187,1208705129631617],[552560892088689081,912681701776677926,208698378265119249,96404258054582827,884933703432987914,881626696212654264,64808779241778488,224600077773291440,23642705669176956],[189290294172226914,479689897359772212,773130914716847313,945363367177651975,489414307586229601,269626940703134739,950699417948717240,614748439938273870,826715687805537709,473202021193610661,28106220128],[643283024613078093,522844206148522702,1102338484742249757,762497416287033333,904365586408959894,95666175425101731,1061459648910199375,441093807928182681,1008256576634062039,573368382931232245,436132493536457291,59567078557288845],[1093761092089144037,805261416772286992,682229121650545249,1130779962012808684,447943556648032565,966768051348426442,343186920949579230,759288883463877484,426873749139035910,150266],[1107123852120556959,509213946671527164,353027638877807525,1110238661758464020,1002404809565011492,835025172250418560,268328900891684836,1099245938424862075,316362387858416522,1014382134252705030,655251307601510170,6105650163895],[869767612810754076,1075024820130184932,376911526169146376,848019487017093585,109153265808301902,723568143668490456,898170691656470763,207388943245619266,938461240081951102,152697634782676783,1013968314280254185,526982262503917624,440968215047738652,40980887047308223,2573555],[317453506248409198,205612573655858578,922039994919306928,70202192409943841,1101103684222679023,899420890959347301,404893089806105219,784312226802062641,93589957819306827,589019423907312802,68720400951313255,569420381922794837,1],[535669153304150093,775895206776736419,19012902626602105,762409922020926497,416890809171054618,1052607374460907170,986085938722628791,250982848023738725,866033074667911954,654890545259710839,14],[255275247727486781,701677484184450057,949022342881121512,1078385008990970562,534589619494626716,912247079527967844,639553637552591643,543276799604317539,368164331020866552,132143516511541183,103438094076909248,28180865892],[798280729853173572,866035940039716163,912504797028451302,463052418440187912,125750865783554373,975454623849798830,701144557794643997,829449829348089479,30711554661076065,1089442631315368979,642004094664548003,428922541399405472,5],[18265132833311475,558124067941062769,608965162911926878,91539720107614353,689363981549678884,323743174641246439,599668715167337801,566097714927918384,138722211543157319],[309474890419041618,860756261271687406,880354571666502542,700002909760461144,395746409330345187,358646984000070793,636830326234617723,22631812993594439,1055319052266500586,631185259040395017,1041508365123072308,39478789607],[153328201664382144,669799556226730229,323576115314554520,150262454208906644,513745834000503616,937233082609081195,1149135348629023454,851482321199179951,143891179780344375,10010]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C13 : Array (List Nat) := #[[515992538035866857,293924641237824816,971226591716836079,442204285691597661,468403448101836540,358680607537898614,122024564382055152,145023312710810746,897789806380652905,869361820071040567,782564101982221797,400124133187800439,921564451656193200,476],[892747088968634906,819690564037797073,148373447710266151,922539324181895106,217323313234950507,492096875605451106,609851709433895035,815200192922050111,546737198372150192,772056749520693033,596327019569310245,7539559],[643028825784614724,220027697444735223,763814861923287529,947195702637676018,1121177758161153043,332663799046778964,278810752980495073,616006702661436353,698896785979752113,552178457966583205,708510482116839820,26937492990],[864905743970398966,202693769995055286,35016196577163140,1061659535083248542,1105507732875468713,137050576615745254,774390679570314337,478967558843212893,1050091439376047171,534992527584090176,752188199272482820,1037555152671262887,77927962],[326977958402781092,193972350873477269,638602631234740388,459539651740856586,952949208016633480,417224745881871801,734141848773567214,72417455995219283,538299055819618911,1126942151380873155,8],[137489457651877653,1096563875282190049,998473805848767961,925459503074247472,170668507070950163,41242345062998418,1012799868133584698,394272654181484508,1073470871197177550,338841012050211976],[826574732193783758,1049543002862197802,788931726780968051,644521729271616262,941648748781273339,404054044960044132,1049480016536450085,355593207709696633,593228407336996898,737537107742975982,2483504417612182],[258624715830676594,491635023072789564,411006755729209552,519551997682861326,218275750874171840,289743847901556845,122338667909387964,818554839231867984,1046505492939060290,213548594887199030,126721655344478346,253631558538498144,103384932097738],[479023818664544727,17515077909156623,809285158565007927,359892260653865330,283586806474889329,20952780017635412,239847476650564752,191106684847171941,431061844532520565,179443263116],[596720380374836146,469086196024936726,570323877384530100,871772957234951431,212217494982094834,207366323844273362,1036376024652923739,653365025168474810,955093117520298110,811866331742],[1130684705587293854,396193401534583159,32456297597112974,179441650785750041,368835394311652099,352487374821300786,371112616592935164,1109536891580691662,979501733844946045,810465930831836073],[249777399329767910,1045015738822160850,599953899071232610,120842831383626496,1033647462580671206,921095300388886489,1030307056618257863,115114562235754198,316105001316142719,535040809855931796,352907334234613083,280675656133816275],[609461486691822739,841234310053643120,521937649780903341,768943724435542394,331978740388418501,609586697824039540,631829620969326036,897834178045290573,414304587565342049,25082884091105934],[914056042393020888,526436875719323332,838505100902627183,741351632438920883,204094739332816734,570705532045451391,202327388333344326,882236717808256929,1024912932626076807,714256920334437460,983821790805],[608332374629696490,876424272451265010,814872704583709767,103686107983025864,199006321563957981,315947885672947945,1055618942538181057,190991648286586455,630468808454100041,729945167246716594,168015608519091463,2],[285153365499355307,485721549555312871,149864287920011591,67004502849281213,172756208862574626,1080480775742149438,912940319995057194,1024166538500582565,338910897190277080,1017096335879244462,6507995998294],[965292228942885761,836236581464291036,92958323236966352,822359822281729204,717784233788655468,882341607278483065,445310607174963491,808207489002953374,156447954255898323,107795211782329852,1133279147684907134,841989830341918059,272943287895040388,1042659754730962284,1097454662277319097,1085421221706217010,57536419710718352],[810651405083796573,782975284678822067,1151579493029851370,1046612077099679619,1016586434834879352,67480990575779595,1084547699209737428,889657640648002851,695258350885435851,446306051208562214,27700844],[317807124640841556,111178301217408288,431591539499019347,734946939646877691,914478760209966712,1062138138244566505,264305037725122896,1111950586737535659,1145738511808858544,418622205727550932,196957105449528],[55745835361454942,468515867957242382,442284491169103746,238921265437409639,1083234187082746627,539076326924288526,631539151632403776,1089198234039596636,154370670956303581,1011759],[375465702254676641,1045496129352689155,681274226607963583,303951626515030970,744580775778726031,391635777030873231,908339884567615353,944675460896761995,751534654874604322,1049501966408175250,1125750418751726787,784791782895233592,11],[555837650994244491,708277223576746737,363405319915426768,1080858656099075501,1133752603251703543,1056909888093649737,832583948371680182,632907218041586945,973721590024263806,7166038247457],[38245703633879166,471275371829351638,524813270076065151,163473725565749775,691069081266800424,972449073031578396,45569081116603091,212154199676610166,833945899120591836,32876],[373595904304213601,110620693179490607,124339177551122679,485116239749197787,332610433438606773,1000362394621167808,574278652237473923,1016738683640253733,120652658393597673,536195422518748057,1037731372842283386,664185266123010220,267588]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C14 : Array (List Nat) := #[[244286825913950305,883268641829267471,912821249195713430,538706725921780947,471652859987539951,466763280671112351,683006056894488875,889528308403292456,280538007983039379,555589148359680594,1036333353153910661,1107560581529881382,146],[511316434593231059,784021902966520814,640071101433185054,465421413036390633,738258750814704299,641891877780592443,654545029507108628,982688280595927214,103538762369177202,74126309667732842,202248552398100],[785464361760302379,1080516761867861991,821022340458832783,887869088174642654,509169671664117600,330248079295166861,803953190217052611,794192735715533367,1128102486785587875,574512999754793697,270866463955472849,100355792424233009],[592443285259323515,503030092621785700,147882577513716126,816540315023718488,846309529179448767,1026210710723226867,697122215901190086,1069860439742413770,475950961308364344,373637552347023874,1014716512468300387,602877674088613614,69081068609068121,446216624394388089,290],[1095214846221960541,882507421418174490,440046566942763928,875502197502200617,1133734162168608328,125432622754786414,768113053585041990,1113740981886721548,584558556917034629,761847794411172173,70180500635473126,169700145783925572,769162681545802597,710242869960611304,2419669],[180682951093620830,970845098163015523,677060118483297321,1039308202313078101,856993151650806628,473480332200506356,1066564033290208451,817515877035401747,356311838091492281,158640890418612742,109545212811820994,137886460298703714,6119],[779107377277040735,828219679961626835,562941280575408341,842886624016387009,603038083071550720,1103860983294759351,506722433927584335,102695746392431651,142956419625890781,709633958728880107,304895056794271],[692613462745049723,470573592659693850,219359363791404641,424326504626286712,605766419404281394,763228401739248040,939550817593938446,1133686273107900962,691388415479286404,869267253251994659,23],[978315255554175141,552942439076546685,737147696595489030,547790179576306856,421175432965511875,1041888270070148588,162066464741385256,1085939925469734310,749528864821090565,923673652246891027,2015782694361909],[884446960428053038,1149237884524387141,628918962002580276,539899989357371776,775719199763669205,212647454407160859,106358537054029908,763213887521534465,245314812391853331,480940023869548171,222080176735706527,723968502355199195,204404],[796310147166541756,550160985516784088,1048220650400844093,34512651246225079,287019661008872703,172385673644663938,743724459051731382,522442290410095379,972942524841012209,613618743147406883,223008272924083309,1],[249591628359920180,1122513053653733340,150499875536417718,772262583583329419,623918149504396327,731080493876629547,1002637995979076811,1132262200505472620,171483898020469904,1001006101158772425,57866222417690647,646792371899],[199299680805386493,223315197212484930,489635875432721615,443172302917226924,216731949104026113,41897448378247855,1139515667854047777,5902041347],[157600049116802001,21075023132991088,1068463158945433729,513992861290031627,972058684565643027,471083852207845614,83883057004976365,40665454317372367,3],[530384980779169963,391664015676290536,350764342759477581,384827363590379011,548329649272450104,311977856380465000,454612534750495416,728073649330634979,384748434702479036,69245881344],[763983040203870660,274074224370932899,281387336278274000,247062500393787373,448058759558129864,968929918120398216,237874845583975359,624927144080756007,967153554780308947,708525360345649661,267625332453236847,509008748998748549,5],[302835475598837754,281026052025670468,901137818713380569,88059389928745121,441702580051557791,835299292208605146,965947184250849544,766019965031014622,1049661540659982771,374723727245579125,5349729],[286570526316550072,544814197860647543,780115909826762580,510327716748460454,346847789526215377,119195255801252019,521295282774070294,1003625911443383120,290938220622987040,3609769],[681557596687836375,977530159367270756,1136046221481949798,190577570382736270,406467422380709664,445703161028711317,678552693316887880,612792159079144791,856141994545878473,1078649253974971657,36241289],[6504367316189439,47887186012606008,942414655156355384,138702624267919605,350551718824760407,34148033029815016,1000119702589350560,603240566064643436,336863333610492086,397767304651242681,211280106833796745,3073873771292680,401],[582345161256571173,983232853748625931,282606786230802431,554331303460448472,779218315207485504,700857643775630315,306477060615692945,539867599763578903,276296194011389867,941305550915289480,164540436428419637,48093033045669613],[831994436728543017,723768066263600099,558105400998206418,747979024643687415,83665919786295149,798678921891168219,564020567176569633,461189655669575349,993673310597860282,329388905272801139,849036677156493870,207763],[876367498486714863,688837858328307838,538644125815790452,352729764123744324,1066617488732884446,413529805017642361,441416512312453695,721338183395147113,221515787836740896,1058361113910304389,1038418170463712737,19914135970657],[869962591600312499,152753050757350617,319781658334544734,987034042349062063,84340235087469828,666598812813616445,40497370090934719,1141023890141729231,891418925514046303,870730998333440]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G10C15 : Array (List Nat) := #[[651919975116877104,985278392105149167,1036451898840045706,37594440005575490,363847899051283435,1026247180715822872,814444057047463449,594412654048308298,168423633149607364,265512184137118581,559029005926470870,222378391704149828,562504292070498387,463873219372187296,90261530603651],[269203925149206784,514717122094167652,358296947377160789,1067771776654461026,391353628287834810,346984552156190053,568056893180633568,899082541345145728,991204924418402505,982762377349768672,216928139647878028,88822743157],[12381013905871440,452102498870786243,795879310931285922,521127804910067171,1086413117028156329,192129113896613770,205390548038036748,866614335351572883,227418872413157789,664933700171958177,757819209674310685,9262975427029],[269122417102850925,913939012395247078,75587788828106789,898875687357060582,122842006940519135,893587919027783445,1001568117015547001,593726019218230866,19694],[192284443206757841,910378604819167254,362213765639770376,439670752079786245,563213490996722319,186630104866654855,584669410156030476,798970716775636862,1002338126803199833,662881913828116498,40782015383631670,509353546125757613,1093176374893069970,757668283779255757,102298667039257344,1949],[598870007764094892,382137709729245755,644882860287149643,669851216033681542,569329856605507478,227889271821609892,292699003534803856,339068775411705116,932486387498539038,10025464360973286],[974655935868098567,1088596419422613544,227074332833360720,782222381810377626,86838117257739774,580166806433029163,819933889432182495,902701996559497596,1923414691833811],[1038993935921750342,1098570795660600658,429739032325555430,1074284633763792263,27960563628830089,724402964112217567,929928533544180160,996796121311486197,428361354229742363,1077845422105171443,2654189046919],[203718328367190781,388535904523296281,782261991302629059,535402383351123366,174790030585759287,668499952781727714,700730722005454569,866686212157419532,37484523342780712,923367824398109740,334204874927078989,2249969641541872,1151293],[411865302565440637,173456396880079839,750922923349797471,453795567559642010,959910976750174279,333518889297351176,214441531203128030,1125852150548523100,43124643919194618,1128161528404970883,364075420733115840,932080390022400438,2965566579912],[208651532507689214,693752677514355490,746521192143717819,573722861074890399,111128101354378728,840855154452358758,882296498735060363,115525208182628090,481584333547919494,702658561425025671,18949209767829358,745595452383071852,538040193363074246,1622678468709],[860619096169948480,854988185489172858,735144197083936271,188266293558235296,215012949796125414,1130722412371616310,398859929948621127,620238282214410638,148359145320658488,964414386596849997,1548996603518058,10952],[1104214982680120095,68703477384895300,687487122607467282,746319216809940248,389730864295202250,7888791417594989,571536850029868567,285342369974329105,1095827855357219221,58517782749],[347640375611723784,99160085127806712,642149192801621921,836004799234937829,521585608889313053,864155584329909148,501495538420121433,581811315686719739,289267920770703854,142620569014221],[737171365814110637,585043364775503634,234744433307222556,398502504574526515,431955999356768093,167053833499439660,93748194402915721,333971761637892351,37358977323370866,72777050327154009,276405157],[720290777434571707,764383760697746269,490778888534720883,934903547299175805,501894863507878697,48662637720219998,555320305043585376,185646269036906562,763880871465566228,307850001743423870,901651801765079892,68845794673603596],[509192243690728491,143847416472835800,357349241782135729,879414608119647866,920306595359030409,77697292901832006,669235186522334322,147608429110260150,672]]
def G10chunk := chunkAt #[G10C0,G10C1,G10C2,G10C3,G10C4,G10C5,G10C6,G10C7,G10C8,G10C9,G10C10,G10C11,G10C12,G10C13,G10C14,G10C15]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9P := pageWord #[#[719417783410412781,1050169111442735757,759501007968633740,383595514999136623,722996449723653010,15906159644905610,259554805276034392,946462230569071796,793092721659065864,790465399715040788,91335491744963333,492128874638840816,1049460510973232241,773272970517585430,275543335340365982,1013945898418413683,288957380710473225,348142371442621007,1011942610402933589,509329828117433083,355112151410179918,135162868145807913,978447634198677133,1031972409986094484,358222546699592193,183676034892228715,796891676939387570,450930942568489047,622346966749402198,633600389463906146,774938432395094976,383798840556093954,149970647333075253,191208991616152456,606362646689672266,864745289092377201,869663691157095322,47386014114852974,370041893887509267,1031435988258226866,624398993992395395,564645584160829336,325352222098637328,220195633058219405,53086278473582658,254530509060829319,1037394615887866526,215053455419770817],#[392482413196172312,2706296879828599,459100753995546721,435820321848733323,255652957017348249,1069074406806136202,179022512750088858,489590603405157663,473548002744285433,1081287344606021073,175926621578473045,434664589224110139,24924978437404075,146802192500206947,73830643549170520,1009656710914324672,20619452995167698,1063229696572883860,252390295076916922,258822301385504480,20698063463199728,625536395115273951,550113684927875812,78407626121925592,65758649391647079,435063128747416805,763440960092362236,231207373822248914,622983498145480200,499954920079568936,1123332851956364808,358145311938387045,91648246822854980,180404709034078823,18339600956676672,541120463422943745,556903711451030625,887083104283362568,329419686749843459,421649712932553278,349685940258181650,238480680184988034,454406934100622034,262302700587346208,108516406410393097,736349277981812999,463026401798308918,259407242649684090],#[892489566790101992,824446010913833216,255302318990492374,440029942570308483,88215355687895831,255365081971392719,544347191465009292,889498312152964178,211448222661576027,358100692904828512,885645865627530754,343168101765984270,434676795843569982,1014684170215020172,341147708757780464,661009092565063448,334363292564140544,777485402889385867,630868457177949248,630589721812200659,7482738188147200,6482404345915739,281255676122930781,394119224673265857,1051421489691690441,612235289153970851,74763628879113235,909815189891768525,632762788629763969,492124566474771800,199008770402921153,834826838095716437,490736121154573333,534647082549113354,1016261129867102594,900303563180215707,601518996368493633,588571467386485760,620677642078250539,198219706695364160,32714441190914728,227243440675850998,952097920487142040,671141956547535425,169749371135711242,112067063721329394,630543489522175020,18262541886298459],#[799306072839401729,723513522679225139,518864731961171916,428440878596809401,1050584893248681698,66260145995824675,368199759997534860,298082090147910741,786102506450395778,137969070462036815,27304264997992165,315018122699061058,615678302836436701,32267566874460692,547615823137933608,218746839151715026,827073705446856600,18882846788601025,797752494417937929,580477632474725981,32795752501667363,173301058241106264,25666597054383875,427059485606846616,516257738302000140,221117426173105665,475605369846404971,254862116568753736,256728083601299631,14852251154656648,578716201278399756,319804728725096075,889508449972107136,327197432677575134,129835324985403030,561829908595123710,810509406847715753,797506683684093761,894813852624285283,240990031009383172,43987082409945311,432444126743325863,405123801479907752,161646907447488753,590051349534209759,385823294880593040,1046036804281873363,934901337900908682],#[436226497452802300,453642368729118695,1066313530477137643,204680927816628050,257032538267234826,707193802196152970,477705729658200916,435722372174139523,6057419585558529,493707826500182635,23470848755943703,182460271825502873,977643039061182405,1048609282106951749,435361646416777967,962978775017519139,436682754664978027,276725368239863632,313623460107272297,981551358715614017,629662648661130784,398852253146156101,223545519929550005,155982243454157256,118286296621102419,93093612948104857,761201144128898501,347063743640895827,242363714378752859,9501441767768695,207352040245697683,610937879560330520,286829846794653184,329228642570413148,435599729049055777,255204908603405087,399212263915484670,23010619208968642,619351148946348822,288870460902685369,709322363761001485,905293102773186560,30419817305802505,1036308675947870491,728465007092057435,629948443510851713,649363761392761919,240978480244576369],#[291771836316460899,414624903418475121,313780282350900234,22246086698554674,360858963435433439,480673737090940574,671649634739704728,329212291397697123,558582898942640412,799627914722781696,666261277273500346,822571894600730944,851400262366252737,168939249608980426,464207426854949924,303394853700584595,607121201600918516,60102826816189537,308320849534200664,410918825109315776,406771913243686450,893774061349608748,18259108949972263,296534906285585600,85261737380337090,484146072303003009,216807872930476177,239289261009896832,579966086675477609,381081019270059290,1050970901254439792,370152830155457106,329105965384220179,912031906303602702,326526194588383189,3440235331617489,437711745312195116,318691351032759924,238237332558760777,69295444735300827,212377859045348866,1067717266180685904,449104125250511980,434843815093336247,10675306788754033,937923041669726451,519141415368023553,906035094047013411],#[526365699827053738,868272242212515863,217732044984517407,276955241839814847,666427988422934394,585031675407793946,914865309278989316,1117405314845705176,3994544308103596,325046075837772479,713496337337717336,29916369138391529,332564989552411969,1121450616390123201,332616374480351280,608318356477814490,395392093400653122,776158560677026554,220684658248267170,177971585583460493,1075205784510638785,631715028219168220,585892777281224990,552854355043201352,1147909528703894686,753838305196316457,190364125044549444,1135752734057350330,222951420067536960,1040389730545052364,435373792800113517,1066386362930567708,224899509439773946,775516678221033166,405378217634206346,943561739887376330,187607745756726056,261285941402712577,407876977924940871,380743392764930969,782851926173235850,914558867693786256,8740766197031837,55217162083836965,419934425559168339,8216806314165616,1078275937195056027,397267413319080321],#[1081462099980862073,560464739527243720,436335161650232849,257096724185977581,264812428685776281,201236084691474858,588949231994820499,732840593560335483,331062069089558852,595695608803641642,253008236980306726,24863980709856032,90681818178737507,771347806961073310,1138252360964436097,816043746948695300,775073373277233303,562217396964788568,58385236303678157,299088625009105362,696703469998115287,192073026262890099,332753325467096205,292339072346424099,254681155749147385,149670270249539032,7296983061370570,495480282684407775,788716450629828158,108562731277637269,464471921438172269,509575271067738295,4879039993530033,319244033937194554,505893902809596161,9427666911460364,924407737704556049,1063177732832336850,91658767537396064,310950785078838608,204140693670632057,313900314882393511,829320035196962448,144562235284358361,214294962289784897,325593554325985637,308388146410854045,1045090385776390249],#[346298720678585112,148636530580305644,800562227564381709,204390566717075491,380631254726992598,905559438771934328,1009840980880621802,169197289101489478,365031463093252254,793080660942468235,1012303813981912402,326952490721410361,456677346002047819,103033153448348963,459189611939375819,849778285147799725,473466202735671237,622477927183331876,431470553315427345,182994028488037274,169996060164052800,358172805503142286,1117988487233059993,992013702965544360,1046382082942253318,162689479175421043,687764045751621640,393308037324352747,127039869559041801,749912425686825611,797982858883409408,916565139968885292,122317568848557164,594498795442997426,1087668357403809187,733530789874380559,1133165746338694158,510877104088447428,753620396553011992,327847048866437434,710829989595713547,865197006514506154,404313141917964942,768052874346939473,495120689752004045,788414047068718034,377493314192144187,5313832995143820],#[344532674181124363,15306049045276301,837733181557429329,835031204243080253,325260087817278549,522716780245920770,275178240596062687,74591741428507169,751262266011059221,633394109792782350,577632586488407002,774625477564084305,14278822887522338,73783764605519859,53799214358419635,646890296596064731,116183721017472136,783355721096613989,146938203642407440,422391344318431524,438565968500722313,216537822211899458,830359166913618712,151728451905223694,905753361085630689,502547761204365522,325280627278000146,624721713708100278,170155954146157913,706861338599791838,1112443899940509807,890919256884925530,291430190174705301,309526832363672870,325253564948297797,334648707217400579,404312061030735374,745838406869568064,331051539281417644,501369421142011971,439265903385253615,1027803138593584026,64924871420643075,176268349342781213,588076248021772475,961566746772206947,435908623336221827,434733361024041771],#[637247399201083640,729733875527033665,354116099257749906,935109777361752252,941557395919561601,342052593966230037,560808259664785517,451192533664755994,293405247282092268,599891944645174289,340809356648017089,421140570120709584,191504841641593387,23597375742352897,595061475467379659,3519421348614267,634544829427386136,692121507195336290,1027330048326362460,435800300375343948,423486376364837435,253817805105836698,197926394356346576,697007993364699935,1076968443314477713,908608322450432884,291707937837220566,312346521159106701,28235523277842331,674590656262976555,675034457200399259,194623929880775344,657303533238456388,196568013795435270,113089883362942236,1072105038465440251,170856282299876186,742255595162472468,85631238043565817,144515961575974410,443974220584201951,147541031993362,470407922047036237,1041259167842568731,273678155345564893,1006614281334192329,619281662248428673,343418713861733959],#[395149898013743414,24498360927585178,145522985147338635,143377265487600531,3102165210234105,612913955201422809,208422532785519682,460752806639916080,27927940009183157,512250104087253131,646927999411321941,608597318971673152,1068163202816862147,766285252024280170,507959758421760171,317627637696997639,163240685316805098,39429939223367054,723576903134734860,507501309459404436,488962948550460310,22847088208213514,12632427692955279,886096510772448106,135772217615605761,962299924503121601,474888386079466169,147851892168862414,33160351738594141,314858180218259770,211705363348985514,210086000012111192,770962939041974418,240607919183896849,775602874822761326,183956315676351802,748716060567451685,457713655841076504,802593053989991188,176450924188390546,219044650554725459,579729687679416094,257782163317547799,1074537124303127642,616473850011518914,551234201408830035,248720283132293315,798602450246591722],#[1072321806616595990,379618613715309750,1105129837571398421,170274233684871962,226069519608323988,47346242389379725,126533655972483200,341761493627317377,215512132670985459,8796726362635048,668345949019351552,541129161281301841,797314603335147201,331050962136694898,40559680183451218,493661070992679774,892224421694804051,604445638908976067,226104227945313885,658375231029095144,257841249390691209,54769243796513816,271167209996148917,815662721474826284,43606676866935138,662037091059771726,180197082701973637,1081288255659626898,603626893073678484,253711843816191677,1066655484228895321,1039711463712493546,271478785586348363,1108314192513778841,706310885323588738,4142205832546372,355921526767842449,223561603489583827,89548926201562448,255434825181266006,894814798799032846,150608810608219657,785096690509653399,33099923159807784,28657793259805092,32840326112156915,630036916599698269,243997891341091521],#[491357876950599177,724011043466391508,361509683551634129,1019494971013252123,942977365357647306,162773999632066582,428464009034362544,329643140755613060,639860275494945432,144922794678819960,220303931982190295,885850682512835600,668856797465191169,491738337276211724,757040118434940251,468800919198249025,386445962878131487,815149276887517566,56190137591602706,148413026597743438,75404902599625460,564255022258815930,311360268025594651,125341293378394989,37450648742337245,526756755641073899,833835745343277144,380608394943529537,434599436604448880,880650844728361128,562005128763753040,1067777464808014940,636565666524611857,322113629543814337,255094113077820085,901158230669076418,907840100849237527,362802568717474508,469752156945017524,792503536972504995,323422595068630733,368139063418632206,745384593699260082,147575033488417957,435714111570305028,299438202690290867,1978595020574336,806279270086539871],#[453463141434376716,224948811756196482,29389685589771155,25625231644746268,727626999659127232,182653778718140419,508068941215060174,408407181173046465,871226043708356557,156082896668435541,27756323417888886,1013254258503783118,173471096732919259,273112263253395205,693563420370418190,1045340030444754368,1038843483219607106,145185215436657291,1066154036869174204,46418192314616306,372216335128690453,696656950881277620,1035591754883498962,317315827613049364,400885249112613518,678725492631090525,491739348797692643,5128749739759198,855739173372779058,818858239190316251,1058364072443417693,235213231492244063,290945328702611876,1104543412505119426,77412447371302091,356473529327589592,205624577588215933,144146800727662102,91137604328118112,258474852364041056,956452960657742640,204075236184295883,117148332220693697,919245127659659920,774641350465597505,435898142620730371,352557764883289633,194293201982850145],#[447552545287720799,1097674817889596520,991214673536091738,901164130381243720,370316109017876705,936876388792518642,789089884223843650,791583715609703762,601935848965247119,278756296962377349,1012503466323652499,326686553584536267,276669900511043927,1103460463540569482,284989367716056339,563690941585648654,1035592202067072972,291175693511638615,32009192131653939,440857915430713959,149886184267930257,470974167685326800,981784881311875821,835456119541249458,604530189130539864,302929791541936766,316603567417394911,22207087839294490,660121158129424856,766348138476829821,849713092836070593,12150704819442324,355955437130487965,259385732943069816,634035668743109968,212802998739703297,703655175095940747,273889260258181122,752500409759472904,464775927728982608,186760108498849801,98657577200979880,466510496168297823,581463602176567995,937174794684175241,910088738481127010,266479355210825007,946442122737747866],#[178327276362959554,605497271998094873,16476689652380173,1069368449748567947,1062707630688743515,550372795680561232,1045987722745120941,617490995727040538,482585000786447581,97522327646213184,1009317161992143596,486230789014102508,543603669949334351,739897986981492525,875470742921981626,2362618470850505,523440679591755969,1081085824283955316,30724572610603598,417188925750123208,20253626765481139,28324362499700483,86139138787261911,542755142853670534,599848921795432449,615180767671622544,540476657600040014,180509779507487721,2937048122460242,242478387006951300,187815727645162510,456627362398590464,435602319491969046,129520833047593017,329510581986890867,329337371862247665,37823491012656718,103866225266882273,508744932687447145,170982406653020482,259250815121613376,710209870451729597,583679154559419489,550387644675668737,378804416318957217,746483976561264137,476308107843580013,27664826813991202],#[511190997245334467,232787575725200346,505911385083992280,823005203693204109,541756217067332995,198530517745697561,482937600635672815,26451511073014620,74213756204727291,152004302418097104,315636251362338416,221648757393392907,496401759033536322,572898950658727946,199250779255662081,462016033531871096,35571997870139666,910366664945252555,819383090842576099,918845675392565669,251071488923108199,378927797660205198,907695917444572378,397447419920657089,503192240582485105,707045376134423693,291719403355024987,453259981884496005,226689679738254672,806229891435177888,757188399738822358,454908940976707118,525481546148942144,198258104234022827,384160723054121282,292223923215401034,229895531060530010,49890963589481861,534063953833141771,437494485780326339,459713592083884115,426310511728001091,497129607119008412,25060843305837315,208645295232613912,829372224062338777,632036789248820473,292343444943878302],#[28292324510237426,382358357897725234,1077603815378002187,525318136558263575,984883646461901451,504907258681255377,1063221904824311883,324570573684982390,121153090597683330,919861081563562408,144431899397854465,367255563699300920,546989635237983720,887631821248346893,486994659836958917,762860895793714413,247745200372629258,505920223845977747,716466457718437613,954778560059872780,876838071427081286,27844282138358528,423894179438354632,913471962420881722,434379726131405249,1000230215144438384,404840828410913821,636150638182335312,309764873387340445,181838895959704605,7185743457228178,232580255574513926,381403975155805196,433931682634507324,168744468859005351,367498825232914678,1033445411360630533,597408198614369755,794688024136476481,936801964309716161,473847689415476509,897191274907313230,259835493057631365,310959535138112228,99713379898692546,262973708764739282,104572633608210169,362066828631918536],#[461819784199119445,586732035122234117,22854278362890354,39068002180089811,465370804365127364,718351647122405432,167277940954468637,44549205838568728,30112393808363129,890584013018818915,49094499891195874,360672563757924946,385727662227028589,1117365543344895220,630410230303763045,432799816118190806,37398455238301642,56447862799085177,307394455175227982,99222470168738816,414492324393523136,54523433179127242,406654629333734472,156377032947713414,1092414361504525672,827308057702012884,293011607027607558,312352196570681797,435083638134674078,3053465458304282,766123625527961673,908018517421207769,470991250896287699,498174078088737978,241421211461001557,40416698989842022,561086292325400143,6251379066718578,536398821481859539,403456222675914386,196577703018014911,151166359521830411,630419027952709701,352211664696850515,775623508849346806,244165839510087690,398644674543063062,998612322500240008],#[530907568593856010,54133847131926538,126835532380787264,46981596133246771,185704178004011456,617845369803286740,1023166670852824589,740793393031706572,33957318911857750,494178926966419566,24497222163731868,207315839221550803,371335613690196298,639565736300063245,23703412342199820,202765562088599628,514474912724550710,293522905829513337,446788203428984978,344306810722791876,565911067422308514,745398454763296704,146453455559409192,433058254207110198,259574162275440472,442209307626340976,315300550536161053,513463357446673557,887724336122631147,486792775805804139,339223794245505354,221100386460603091,381732394147729432,32746496854417101,1004365625320344758,748672090043519090,183908521964012330,28432989141201467,21798381974985047,79460688226702259,359214557344088344,739085808868965062,457136985914463512,198531555769286679,435487530967697233,313644214955074417,383417412571241378,740384910727347669],#[382852858081815054,872438589234779661,580543533271563855,216863364176773635,582399656492311023,227480205552306571,778941683789638751,396381163830251725,219274350043051148,773045965713027159,27469663789391055,255505796157876286,176741080834811240,90144319171113624,475979145617152179,1034055015501788685,466506858882838468,430297187234370195,1136279300663087244,169776691355963906,331584909409796637,744036503474160720,488559009976362499,46918042369690456,435685047394972425,315767782356609849,51632310730572585,646931493697951378,627025715076722839,654172013544273216,1010577777080417821,480097919412736267,254446590203324609,170011608277916904,46229824612167700,481911834327415427,902856886689690301,336413533276384854,513789405817301279,1047092952848975530,179133544416748802,764861828570653013,660627058706323470,853338056055817837,502318372509597279,440675182358330556,260963718739838461,512583014536987656],#[151805851315553873,223441243725552276,167215938149348738,914429906845762476,433685505033638001,1063927036223527784,1091668077533667546,188120405670768732,791231663703371480,638703534191575885,167115691657397011,968268407642212,223598494403966158,243452013261014968,827897752819523295,806207054301000819,42834597326147691,1012924126940070190,436218251706474256,985780287882304389,917410521601126049,803073794672697217,403641129961416840,616557624252437818,934033274346570659,489936428050210886,18639602013225944,161849118814035307,368830898515245527,603545497991867585,294426332618950553,630948234862199455,320687063037382008,308441534695776811,298607720049865,299031993955696152,707659195909131399,867793041634067473,774927557034672284,434909260672242180,1009019080738603048,145922885255968755,816622522752043935,1122212074146980539,742554302618544076,1049343937607735402,32130109469199011,930966559634530920],#[723513368560290802,708526414500313822,199008257005008031,454337207797798784,325965557063559337,435063208335176737,925306244810866782,353300142017093057,725931786649283915,824177040383322748,42512346023818453,774623894099831388,343569438896390233,262075289864769538,72387065683038992,810753871563610974,1036185448086697061,997309335025840457,600304991299970051,507643070468945271,685199716839258322,778220794942635027,120814655269415317,81906236733983889,1063386042512766723,471815444362178589,414738135047038175,310090222464143965,607399453259236802,10798952908965121,295989890075190008,360434637176714696,771985408754619741,561314061775873750,685613614843338980,534819540897121507,177673966499241620,590823461586445458,631928967817889736,331028130832518786,522926811180546366,307469574254278741,201758945308608698,664570328439396314,883023886368684044,1089645857748522953,334163732333114948,561567467957199475],#[908624185853535069,216631006252445945,95526505183554717,466793327074954326,439113884811293960,330231204042214573,22777494985865824,598540295598826549,371170016422604000,360653673283576914,1036656193378762421,704004540777170240,905649587944489390,379330480944226379,455503412489292683,367325675857694610,646930168430253376,362559902774620785,865100817872912899,70087614713369696,9385077229041799,252369578244978345,236581935746174448,118888714440116499,234911663542165664,817460389727253787,342732897376968326,30114185827135542,297612099591836197,102368394144647800,612010880889938113,962333505906508481,512966234553385073,919089628468380438,147236876972012602,877568647411852300,37066204733528681,503074145358427850,548280490562676881,905437579616831123,724600314009368330,122114005137742370,508750572188076627,77347924971171522,147880538259615567,34873752774060768,221490178204698569,454901840259166018],#[434891691372441813,598918828365922840,188589206977691944,156043643834240910,111187253655457806,710876058086021033,342711673515639585,419822134625646663,833862690744101640,455849657633584195,263285446662987211,487060203135997452,60857547897448195,1012297356028427849,451073238058216253,631221655282915314,338770759516786834,391862203944684883,397167268780784832,22625803185459329,207452793901529808,33064128420600999,708302140821085086,727874733046542185,475258614182592017,900973117413974208,5444249206509701,1056473940334808217,419942538513056274,255061968990792202,245763565784470408,266096990459840212,345376950950338570,1103398731799781833,471284650076910626,331900426953978553,26249127069565070,957725102236308779,824729398659045782,563359715298977436,630946873862522056,616884454071206817,130917914471123475,1034733234707023878,371063949758371339,828684647867016018,75019021588974233,128962922841642571],#[27033488177505364,368306875109573123,506498760223725720,881439471273181497,323520545270655681,516302535914004704,294532786859697353,499458596667138911,301032609296706304,489283226320868456,216049129341390825,216560462958215007,253117776610502196,1051440458516354563,67953216758423232,435565680074509959,21587262098576153,779449954100911051,833769569043770513,786626683757546018,1123619496323917042,934929946037532259,563460882905487463,312605107064203930,58875769423698506,833770226436080295,802183401043673187,324686979581972930,895183914720658067,320230168806367871,228170657508026257,33848295041846680,184411546119169481,646770550271776782,890112095736284578,599320724489351258,435213306439484945,226285437751800992,870469313926809600,380098613736729162,354168895051331825,26831497054666816,774804002360703768,1625641555859501,292203471368161512,76072496689889545,492299856455793181,131323368896663658],#[131645433104270264,435739846486994314,256782354363554397,858557851611138714,618798244788905810,443970258329053797,121651101560166545,996121444029363715,1049656222194089481,528153975622812398,7037953629750260,183536200854854955,431576586354261839,462608973680843457,387072898614109509,54336583227322511,402361347980963016,220563693595919082,467645488804857504,17217253837699791,504467863426824385,1068804478061618308,344966964495790179,505242648834023728,581049578504615607,294259840579065114,181574148407089183,441707188882393336,513170975969933204,507864517675888740,427920136436451621,220941923776169367,79026660575337026,800329191752356741,263883177616187668,206929646232511413,639933292501703121,579338276246507889,869315135522216726,782301854749729899,316202874755444421,228281722159556344,720985837316380162,180305978319876164,415190504340481037,1016315400348612419,636748511614910522,358926548431704325],#[320123008516730592,295038641913480312,491320345971829842,437357392380829435,1694915929076096]]
def G9bank := ptrBank G10bank G9P 21 9 3854
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9O := pageWord #[#[1970668467916800,5349193023541259,7883086423474196,11824629719109662,14077185598079018,15484835460227122,18018660123918392,21397115960049729,23367990687105101,26183427816788055,29561883636142175,33222089377243244,35755914024161400,39134301124051074,41386788333879439,44483769176535191,46454575133749407,50114437160005798,51522430737014964,52930011812561080,56026992671977661,58842635943317705,59687267149365458,62221091813032149,65036254014468317,68978140790034663,73764109049356533,76861364887396616,78550695884697873,80521295683490071,83336870268899614,86152169926082859,91501569175163189,93753987631972678,95724724920054094,97413987181089109,99384724452393306,103889423859876197,105297279897248113,107268085888033143,107831242033451389,110364860488352127,113743522499703178,116840503375921558,119092921832714657,121626883952132522,126131445853544882,130072989149192644],#[132888426312446417,134859301005926873,137111719479497187,140771581522526700,142461050025898484,145276487105241596,148654874205131271,152315011193205266,155693673204548127,159071854146023979,162732128573026869,164421459637453379,165829246921781834,168363002865979984,170896965002179158,173149314672366177,175401595690189416,177653945377170032,180750926203040376,183003344643048068,186381869181891212,190042006203515545,192575762181292710,194265024425542316,198206498934579892,200177511150916288,202992948297376456,204963685551907538,206934560262173402,210031334879261407,212846840762000106,215662415347417848,217069996473316095,219322346193838853,222419327002931981,225234832902443800,227768657566122786,230865775864496938,233680869346468662,236496512668140352,241001212042077002,244661349030159196,246632223790760808,249447592167412591,251136923215041400,252826185509630846,254515447770665859,257330816147309449],#[259301690891133843,262961621670421405,268029477206541227,269155789564519352,270844983106069436,273941826459427780,276475719892927438,278446663373001687,280417331874493407,283232906510242791,284922100051805167,289145118257034234,291960692825678854,293931498816467982,296183779834291222,299280760626611230,301533247786091559,303504053827224625,305193316121814072,309416196820964415,311387346543375438,315610364748608598,318144326884811874,320115064156116076,324619832266298485,327435200693302402,330813725215356045,333910637321757848,337289299299558563,339823124030362800,343764667292431545,347143191831286983,350521785106384082,353618834718860512,355589709445903592,358405077822551282,360375883846898941,362909708527355139,364880583271175436,367414407934854417,370793001209951517,372200788527838502,374734475735782698,375297769387279668,379239243812402487,382054818431403334,384025487000008014,386840992865944917],#[389937973708600672,392753342102033772,395568779181385078,399228916219790718,401762672164005259,402607509511681427,405422809152058775,407112140216485282,409083014943516072,411053752164480430,414995157920490934,417529188843283907,420626307141678545,423441675535099351,426257181401040355,427383356286485995,430198793349051890,433577249218745851,434984967783601669,437518792464070156,440052685880784403,441178929468921371,444275841575302689,445683628876416555,446809734992037423,450188259514091061,453566646630762050,456945377361589836,460323695691667032,462013164211824229,464265513915565674,465673232497190514,469051688299771512,472711756568364675,474401156335486609,475808737411032726,478905718287234716,480876592997504679,483128805245515438,484818204962285237,487915117085460157,489885785603733191,491856797820057293,494390691219994326,497487672045868768,500021496726324968,502555527598782193,505089214823519995],#[507623039520745218,509875595450046220,512690895073666835,514380363560261408,517195731953690408,518884856775767854,521418818911954740,523389693622216509,525078955933587267,527894393046484811,528739024218965844,531554461331871578,532399161207035744,536059023250065253,539155866620213106,540563722674354043,542534734890678146,544786878335321992,548165540397016979,549854802691610523,553233258427078564,555485539444909997,558019639070394295,560553395048167362,564213532036229065,566184269290768342,568718162690705373,571533737276114918,572941455840966639,576038230508402677,579416755047245824,583358435765061644,586173804192057370,589552466153072675,593212396982712367,594901865502869564,597435690149759041,600251058559965259,601940389574051926,604755689231218779,608134076263975012,610668107203557490,611794419544733819,615735962773248128,618832806160177295,620803818342951065,623337643006634143,625871467653527718],#[628686973569808560,631783954395678908,634317847829182662,637977984817252561,639948653352311004,641919459359869154,643608790340380906,644734965209032942,647268927362001142,650365976857012477,654588926376327430,656278394879699222,659093831992609053,663316712725322023,668102955879348536,670637055521626439,673171017674590543,676267723555453273,679927929330108771,681898804057160049,684995716113213815,686685115913890178,688655853134846344,691752765224466833,695131358516341145,697665114510895528,699354445541734831,700199145416911284,703859144915667387,705830019659499974,710052900358646222,713713243572267486,718217736770992618,719625661594966520,723285592374258175,725819485774195209,726945866868406803,731168747567557144,734265728477346346,738207202952825393,739615265198963263,741304527510338118,744682845840398922,746935264280410710,749187751423117918,751440101143644774,755381713108421231,758197012748819068],#[761012518648326791,764672449444395666,767206411580598941,770303529929325225,772274198447594160,775371179256691386,778468091363089091,779876084906527438,783254403219806932,783817628168616670,785506959149124324,787759308836088551,788885483721525998,790856220942486259,793390045656505083,797049976435804934,800146888508644113,803525481867635484,806622462710303529,808875087308737330,813379649243720507,815913542694005578,819573404753820502,822389116794981217,824641466549062507,827738378621909874,830835153239006076,834495496402287497,838155495968177045,839844827049388965,842378582960020391,844912613849250739,848291138421656508,848854225864387525,852514156610112459,857018993506905052,859834430619810790,864902148683414512,868280810745134082,870814635425598477,872785510169410581,874756247457504288,877571478344850468,879823828048608303,882076383961119799,884328733681658943,886862627098377291,889959470434946127],#[894745851011152989,896435182058789996,898968731794218096,901221287706745979,904318199829916804,907133774415338639,909104580406119575,911356930109877407,913046054915173542,913609348566666412,915017067148287149,916424648240618676,918113979221122231,920647803935141056,923744716041538762,925997134447983826,927686534198320349,930220290159291615,932191096150080747,933880358444670192,938385057801833721,941482107414306054,943452844668828947,948239087789280540,952743580937682220,954714524434537785,956122311752420672,957248555340557637,959219361331322185,962034798444227920,966539566554426720,969073391285239147,972733322030964084,976393321630420353,979771914855189903,982306014514236826,983150576916897185,986810645151915429,989625876106399154,991033869582716348,995819837808487877,998635206201920978,1000887693378190814,1004829167870442979,1006800317542522355,1008489511100853754,1011023404467232255,1013557229181259273],#[1016372735047200274,1018625153487203869,1021440453094034979,1024255684098854445,1027071258650717753,1030168308212837953,1032702270416158285,1036925357374430809,1040303813160238694,1043119387795996272,1046779318575304319,1049313143272541830,1051284086735834767,1053818048888811161,1056351942238416545,1057759660870381225,1059730466827599533,1061138254128701108,1064516709998407358,1067332078391832266,1070147584190656208,1073244633786351322,1076341545875955429,1079156914286169840,1081972351432646394,264909521727237]]
def G9seek := bucketStart G9O 2048 12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C0 : Array (List Nat) := #[[427748857660144551,1008427630420456266,1141419775631152404,791058814746462507,950523513704716275,956585860780256917,316163822278167156,797849005896242182,562119128874625182,145715],[37228005547721924,875361709266719425,303067978043525999,875975077913734433,323504350525412887,703773473942345503,143165824076706579,249],[552867603871023464,1032227476727798563,293964857448524869,1121588397223790224,491261680458081598,790588187110818153,716093436640389005,692710996398092],[361140898156416415,653533719813929897,1133374331079200581,65147897983487452,1124006444731739206,427852157367471195,884466275065052298,658645131917663048,630],[442967561430798535,223229262050937055,633751236290054731,90912375591100279,252312674471272701,367565397731114],[1081566370639869790,420576055144852959,75345836949460085,844851069290830497,526223024267998612,579935730036634305,459984120811598222,949468390172],[111086694407583456,245081672080395435,975139502568437210,499058578240518984,64903142572802504,1082928300760011406,947009843862035137,70949940630644],[749826360557602638,823047660355049949,1104475967725592489,440071493523384041,539923561542995837,536790963388847154,775266740247488376,420865942808556149,128087],[507359614741268768,810940773318574394,162090513460472963,1049709357506583993,1040974588939953790,622153827408053913,161541150],[455779725146898821,869198332674059386,782508411891560389,133671026085128890,214039085781134298,537655234378703918,999829130724137575,2286730238172],[661551387765653631,133755612628458669,688451111837114391,205029136132598173,596664666408325786,196319631864591767,14046409796],[94991376821562983,1026955851010200755,377990024112233773,354229200460654312,658014456656715913,1037328381078380067,991440462740998679],[913972953557234130,814677122676755940,522840954785803010,822885247049078066,657435859980536502,245945830474246186,1056258306515493515,32],[840361200131299719,355773823147036514,473304397257037481,355321766286563165,452419843537320040,949538039298573546,1013875543135353808,83988008846318572,313536351774918542,285],[50428098602538623,354149039178610156,863886830318794074,511899612021993821,741950734811502570,1109988572058036497,801336292630974485,255883016472816351,3339427],[872502145735523135,566879302714445029,283646376810342533,433241568991973490,135851116394632892,582102759616785687,21020573099972739,272099144017806853,436233],[315333862052811083,395171132147033720,710212575958487902,105576005497652520,931166742337406892,1079055691901517267,435949173239220999,11],[1105153937190301512,677012367978632397,200133373835021058,631854511730661580,3413796376135595,90315662806506688,263872222451438222,392309144285216419,4216115],[1060572697926408107,35591596383140514,53338655828809762,81552741854106034,331474174898744570,504773626354808946,1140640175173606824,3836989],[35635802504254499,139909357788372929,158187331463701850,231520764502251492,447006474221726519,858541716841768141,1116475837151846859,324875440943839553,47929],[199261498050518064,602351995075662893,808925926050047250,401866305325921736,838785159383509016,721741944129038873,651641111264298772,95032830745798843,668238112170489004,461562275123998481,144964984067],[296151455298744732,921583983395510306,12543302975971365,706476143953654371,994236492370735775,357062718372928622,1244],[1019868467370187371,215939269347495864,27691598154794379,631518287018238406,512861166934238466,190550584021393858,80815637],[896281699867394662,479996442797913002,881556483612233163,1050575955140579486,464018253148182330,1035756302463308597,347209169676495202,1070346952649145453,23]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C1 : Array (List Nat) := #[[111195852228447803,1035992162134914853,3416487662691350,687370474750820984,146925157914180105,703765041950126035,236537160498293749,76907],[137391790540678818,933370161675889074,544221472192294787,809637804013664968,457037762824884698,822313623194615812,1002461846572634159,12],[671006039324597681,76308408107505341,776223018185665568,690604978091971112,1057454234961359481,632647394797637519,672964628789],[469875445533827173,289103534859368876,361614410537371064,275048187537751399,624851689613647060,837486243720803122,729946127557196934,1118199300],[460294851219685049,1090183687367223528,800464879795735896,747938785072682383,960620414599278672,374885669463469163,438090128905134102,391695105594955],[279085949884860387,626277149730170691,1066509189245209637,810254856099347226,721216799007987803,629594801212126660,27164291473321389,43],[826994414028387971,587655792054167500,1023648341052399591,195625109372528709,1058560356624148239,338754799837061384,1385841],[270079433563056317,502162231955093188,1152073696856771884,247384693498799253,858845143279844032,199040937514349235,961106541928267549,439153698375862398,1031071],[135900487451571345,121639573702746142,1068649685995583836,326894246446445061,875631097780792640,84868499795189287,57636087748762920,39034317976083710,159072646842],[150385381240320773,890671193692629171,755907444324806372,1147547650601435161,547007961910655139,1143062283822390916,993820901368845706,423042314598105102,26021049],[934793946725181848,469652475118621403,304376143758947055,496224504579576256,852125159292274802,1095814569867343651,270856003880117005,131633],[1103278639463000506,227954200634150338,311552728332288878,409152265679242821,40011889629620001,47900806195269115,374297794916971529,6313790789860227,1314],[1124146316001410572,278078375473357571,699795151051003423,793460961351961544,110572282126018497,811036829489466014,201632711436243353,58002383856291],[607550921282700386,894382114056691032,805140763155896077,794951443887296108,719459090315280242,354570102476669064,806657],[715430329007840035,139281280628335992,722470075695201761,325898284388709782,351673040422224255,509775185348393607,334538034723259410,65175917417376941,77321189275],[304969577092855079,223481934063483390,683954058828289882,165775233628828228,681768379159561235,372141702161827574,211951621857610177,906917804299041964,728629457783784499,157457087],[708240512955167711,1118350312800161535,692925080623456444,928883747908783286,1017638514404442648,353698027551624672,1047992118056148370,480392288547524],[263141993908433926,571080269644087342,430202831439071007,297215843310952945,312773227822647553,269294153178964454,664958044285661684,681742739],[1124021064950252571,103170459925295611,931455197548600654,484643676073613804,952090218672704589,160524003704584427,784529519584352648,454118465],[927223114584651006,755154267095958162,719089163229131896,801027544581455536,1092201267657629805,21353309770140683,241749647299064549,444906323271899036,754159138593475683,224],[783990895928256058,992210744558855012,927112781176905860,135174581511932801,208766416452097097,451738305846473],[309860644752831632,562185541655057049,762796720101301565,410574220708208399,564874547537659653,718509540989274789,5000188615394432],[73964245773359928,892047783473819863,762585513057072619,175330648532365909,816338856259443061,347311900602098464,391600587803907975,838337331],[1016016811070502133,496503195898067100,79512997269458953,476449628960229062,489171408353701131,363545009345135263,745020653211375779,512923260350702345,22658]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C2 : Array (List Nat) := #[[561883768986445947,284667301553490808,1070339008217241097,483554783749714042,873857931317214195,567274047474250664,1058713588272],[75833104451439844,296221423068799650,637782500136187744,501269924018028077,517141112324217608,867991453782237516,221840067],[499561228382416952,757470618903777961,109872079652115785,535097591029768837,634277710041663884,918733413310146836,3],[338843565594436890,101947377579073412,444905532633850110,901609081814562389,207322753630447872,899011243157507537,33],[295480907609677454,299392460395793570,227113853907819882,112938633810303398,773308302278864664,819420936363408954,1123390406376118584,1126250380784345632,927],[894672109093105870,626245127098394880,267374854522507741,298330529727181971,473601068378689053,870693764211312375,73954438209417104,304312590493280700,2567831214],[491489341990076843,653531930074859180,428036276496650513,273530380208761093,735040164525593426,1139466406676650495,462036357511313200,383032860584464550,5],[520322709493881853,35386118065027983,728708650790493415,751053585118733161,1041587143398425002,429794774661409780,148234415204805458,432999871187121009,3121159094174728],[95967602360315487,64543987329521329,404011943673617983,105301846449680468,1000185620036656786,915682580922703023,328167113323537426,806424616015025800],[95747755660585057,193488130356245375,427962316023598027,881811517317161854,302247767648883267,728367810025554275,795917658248805146,33],[202580085998969593,998440453758813494,641903508059014497,1147982193618899405,299952864287506222,434253109970108303,279943],[403226277339914217,1006480102207748343,313470952765278143,333526828050394407,41033199852812081,946706086497072950,382517618559044619,183122542659113930,8229080552306707],[424484287593452066,790108402408113944,424398978589733113,479659388482753716,768360980212321902,529812788035961435,81253039662835212,950050673825787335,26168111623514863],[723206598553297670,875680567084701782,1040874700146331075,161895559785340536,695350277801814242,96588419554419],[630500372644940328,392369862025463433,1020219165896308814,374408098538411121,656688282428488932,691940813337474857,946643845046439320,1608756],[914130240781841940,180709513428193847,482752949507922348,78854249610319211,1066848237684328972,533974458009335215,838843601116177150,3427247],[336508401985634203,673417532347682589,327068323096907235,604697912414826655,326433675627913265,651717333380968055,997870922307301148,14],[701807414837838087,852175450373694070,628133945973957045,34973659928006253,811201407873783472,1029063177569166526,311471074402528458,29828985794],[506962776937654087,1031598034395302896,837725074589029686,283303919422107864,858994318330857781,510158295397988465,913243224313674794,891598417917102049,502898875838714625,160083924828],[549176948933241900,830409234375575004,593518660069226146,879832301844153746,141914358634891921,516618786177902611,27547599364713253],[849269371472250411,690208549324026283,620124374798633657,281567032427292160,14668628708517999,1034709960303754757,81269602875803857],[797716109800182801,1067293909704572506,1146852976884973803,837006826407866160,1030441416096118534,107121987011357582,604],[1075480059137427918,306053847646697665,506214224814378751,510554585406356093,689403951869210269,350580546445599628,5575708],[280988478884514332,633403051965568606,259300567487197590,1111756325738190884,17657985504702439,195614482020794486,93374458]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C3 : Array (List Nat) := #[[538525612811567755,602850778193530912,410621966304575571,634553007207783927,154097371040161746,104239930951582890],[864733957757709182,126701917449980479,818042538624406993,792898362490059566,186625195060467128,41843836552275170,1604116539],[49914106240070550,561598554660010751,722989398471231731,754373806441795000,234044527256954952,851585432824215722,212201247866983034,478795682142661257,937898591793185634,411284455],[978683522042917821,742447539903974426,89112830895815110,363403060622723805,1122820952295150598,991240548374104085,2054],[536327296217511706,84182784735640865,265743593951121192,1148792351524060296,918142950253358844,905533444746368711,800692737170617401,412244195584776536,2],[338703903968001903,39401973218292806,861597507614893656,269780416967532339,614071270637918502,909154138315117894,34203216368],[25949478626653627,94614839224744880,1133494690736443243,961594425592590649,1123924346573681266,703955491522989840,537890510630036296,6337167437],[436301171727933732,889191644346326460,518880598937473763,1120953324534291084,861441985576099681,918677392850662297,452695654914370673,193989537004683962,170],[564113753242682817,420423907434557218,171632222891578653,165228608025428769,903477476511517719,260075655837053274,199279709219],[73982445159206839,733822142577380614,899876385364205487,729695236384013563,285581477381835790,599937636082048395,906004709626248478,359541976],[799646221146869845,113070534015097066,1002426517709013231,696097598834662636,262657050218808706,484801763307979026,777538571652137778,58650],[957747744995003173,817257251420244203,65627264141046884,1007313037349242528,528873324738149089,1025812637514068037,223556125871616913,526261466918901936,1079635482965259773,1],[243386811142859254,431448821022066785,141264036484650493,385050081614079637,751645528094869850,1058879643005496920,1557577206],[208928860608961576,150560827111974668,1031012878081804636,487327480811973939,796095906319594296,754161604142905254,889350410232647795,80907330093828822,1277334220022649],[402214324522639655,193503178447012879,508552923552200189,854530793265294462,215214282016636530,1132639645679734642,1095155743674453317,2077297839481638],[30531534410346455,944520427358832241,150777295140428324,242478127697215013,286846387463806817,524874335585154118,16191806],[788464947970158255,750623799930322142,1017320829858393942,229288860171972442,701513572303227978,29569531157916855,528770081364567491,101706530490211532,7897957832027],[297247745911076675,742241266872834807,408638954241201,500561554087639380,658020269896986124,328992534307522087,1937555651817],[718876874322205205,522210952554312693,252466538688172526,1065364344187836570,518312964695707929,190306856518468837,427208613293268416,880807526610169885,849601124605624111,2559921292772265],[762531707992880737,495012962227241436,330450234183434196,448759131453112947,324285933021702665,1122513120153428151,404028587430529675,541017188184657079,420442405319102341,546531916145548282,60672],[983179630735680225,267505214264503276,505559792762522261,1138694566645929437,716765603896244969,333511421626857737,558623112338443445,336404],[178582563267466321,159661657933044397,1124769132741547212,1048909222532029540,1023929661619319907,468432787516797456,1015999848197454237,352334606130056944,1],[789581399636541680,686208759479595306,320255348908904912,959840713372408923,153185900540255615,573010452344817687,9405798389501368,569722],[20612380227994582,309080796354819107,172257913777359720,175426826450225609,394857476138042370,390130440945357785,16651857779375]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C4 : Array (List Nat) := #[[707653601245847379,1015050947876814540,1085975647326086572,1115338277164116182,989708032712321009,49087257588],[203588935793917824,313195864682065732,1039988872123459269,842746263372653548,546294614329422553,624384846499992497,283852649628151334,714884907400245081,4745826782],[202560383236413432,527404068228555179,901605789266047673,78512402223896778,676985397552422338,701917470829625855,489394932274790374,922899726842819528,704465763349524972,38138862],[626779519287148637,309619980932878530,909443378544890495,339272537514071263,563771661958571806,729240398524754187,350510020028838212,610186904669354587,11381775],[212797788738097965,300069429211239573,461101415490292508,1118950987163312105,694779409439329733,115849226932377287,944611790067],[628315223641202308,634469289179776812,510010754638019164,266932546532546611,890552983772970091,26436392894024652,288777383144438165,990296155335488650,3996139],[320340731551007233,391187214606571575,937712364063600096,280756279321899331,237831672907901376,108164825360265129,348804019183206329,609119189234852435,958230364146043085,61274121],[524541121158227097,150252765036421888,1064005700716389283,820655733175339509,392739903355838171,815054251475633303,1092725647742596999,5918781800],[470368721218565301,513133124202488305,653130641861441773,366455889268513380,316307598490922202,907942714867240511,1121932849352415928,11723070366403330],[756980664701470879,252205561969093495,599646363277885992,394979013381743155,181608136901886692,1028352546118638115,673831433939647335,945296087841976043,13548982968217],[676494198566126725,1068606136464556180,324030212568459095,410767494112522397,8763935465757664,346731922061620939,214523204849857961,290142153663958],[1113996223438299885,152728775264211242,426912933856001776,324750986832259325,884322409384964029,900343248095457861,62085792047421259,70041816],[815659537538479363,517763551622918859,651753706583877662,19116657389049134,187912320537797139,1126602995942084024,1101946425096025125,285852993411143512,16097],[541947897555800968,926458504280591992,266690425419376115,110359236790254822,645353708400940596,242340480634722340,761059705448879656,278060156514651242,76159463169],[836931208741791150,1122773851134504300,1119056531899278191,828581092245831255,1103723445825384242,441330156936383716,526066910538400271,12817386656525526],[1001022301097317912,584186736391514869,522556045637273277,145236415067184277,1018125364409330245,368719908429009883,830203550382366375,14320458023681],[991175900717848212,873808641516423487,140880640339573577,896827680041326518,439844819244288421,671376966414554416,130231],[743488675912573004,123403936269103806,432369642326879946,581850802296805300,113018589336748202,1137937804951332006,431023516223],[640012953944900175,1002745208697718575,86415058645994234,690845122278951900,1076882399677992080,962858777001468491,155462782797215089,1149322671],[765864118855224502,672250792442324408,823438216759008004,996935670937016632,640140933552384745,1138931404545817003,1006244316670940374,808006043748348854,248077113],[87074281028874043,984097036760219133,359729408379414595,883106733062920604,498243373037553829,201530890823022177,178050865718503232,550972713129343161,294027600141755],[530497126810400606,349021556941381229,670345918272834092,326326702421609489,49477105570304099,660677736871302615,216522813585395541,443806976249],[783753176842211099,675696672155553785,964285570223828705,855641847868865853,587916273861238191,1025219622157713013,1009385721316704396,9139431],[745189942697629639,772360499711742332,568055793451828678,811474842616069069,221426921433896910,196931332304962060,532100310503984402,1070686180210632150,94584138137]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C5 : Array (List Nat) := #[[131791445511844854,637687822954773951,915154117630382602,204595465350619349,893383857427072090,199320760265891397,69800803848665085,548677795786805358,430468966322],[64424538024406650,122957195549446678,960729049329022397,368548341202975708,606523710858718205,1041498338536997987,35196788817],[1093146955423834927,372390228201151813,503446453343396899,360198547585367955,1020500240211409180,132315304785118013,341103882701897144,3],[260080391742157261,835226616244544494,370385382316783347,1003912496196557844,846277566399645705,704031978189095300,1069002808339308437,544792778149350723],[629857287969178958,1102234351771715630,1081683779963151653,333867317679550220,1051461569279356136,139171820156169],[339779109907852662,663667386457019086,448738884497872177,606438064806679246,221698039331365309,446925208284218144,244160615873445555,323646932098351510,1045574605606870552,2861763],[412735823376988156,475381797561363579,1090277751234005166,73894984640565186,705224010909570665,275508184411652918,1101760383715754677,34],[434002471163304315,799096055579533929,98213493398661570,85921467970567546,212420241032932120,494204004148231382,9010126746500890],[696107265996975353,1035802472532158388,1094149135453167594,133764151167525648,1003526454000308792,1115510203167649700,1123369676610602946,220522812179045340,65209485020146],[28023632692782231,264986859745200316,602265889100987916,753316612185902467,838798344092152541,335436714216980361,1111135531296684802,681193385611102043,409624845923682],[661411887556339789,1125435157562283299,187237474658612301,765828336166656730,352642338440152167,545838030368013988,827333603633038041,531470150],[814841614207997170,1054036466300522716,525247135304978448,983861395349993824,129648983233700347,832668564605294249,474045561961180],[547454997401694907,886996015669976625,723548745362103607,507364379113834327,205018655366225660,744167942896839687,932113821186452721,893167907777038049,559078555977682714,1417607],[566105190945576909,864355243125774314,321462125618907444,74701459480181303,913287241183841727,794256549192878737,173815888163996584,5],[37097477166510732,47141092275379111,100184744728424671,601440834991100369,113061303316963559,979788637356174253,899665953009349871,288106207179],[14386872293640077,759965328541937568,695486780867541001,786434417406555747,124871350815117336,460692554246566373,265338846409832236,5251],[408840425049999484,177744296595911906,776171570663921775,1028342984711986463,1059391904731366411,39772290866402961,28542653666293276,945],[819336855558022857,564440036623763958,872080452692290308,596305173249954358,888464321432619016,91375545078539861,201566708007846473,24],[515534651951924446,387938520478846320,112656143820273096,1299515368830470,582616325325780688,45224808626844856,732013432486001534,5683292261975769],[377996959531632791,1120257351497325528,267490818084145025,767480637079477130,1074370880451475856,1146557772776715355,113573151631605195,280516286424668882,814121056997],[352832545052291144,406149001106136439,486736511902204688,534971625275470791,465728905915086528,6674881079016277],[35870671259085505,470676579699308700,281626313957615564,157430880066046297,896465530416427395,661344001640148786,44427558],[794642039303666312,106802794863277150,1126199238014685955,315440388889400989,228380946084989082,616500452054290305,1523732596542],[760467445942842380,1096526946665606470,1026803147304772011,17808712427087101,107516110332953522,138953307386874921]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C6 : Array (List Nat) := #[[633390139485132941,238888073980671502,89386844174096576,59927731054335990,308497077776232355,1075846296674106566,783612934437953470,473592249772122684,250257888757],[616217322673833604,482729948667583627,291313862713325389,455646205925771103,21071695504391686,98718231975651390,507503305921410910,3414505],[68415447514465413,47615309093362074,805059588311234040,1037869452311898487,985209238692088204,521460944377557602,286607609102799604,7148826569],[210502749463518160,599843011549611840,76977291496387962,102074373571845256,622252169652385263,844108073757668579,132799995903788638,594445779243121075,429],[548860595623276226,644576777618649859,754443213384750458,343887439115143048,485412032439763043,889220481519454500,27541029510135],[26295410520425252,998879562073452222,658856534634898907,1055299925784776403,469516563979228249,281160999002711214,62909814643995164,819434193905121709,14413],[76844347489593573,958578608168026790,321385429341405509,745081617602331259,951092491028854739,700563607372062966,566821541363220476,650856284990478],[1098998683590086480,328551404650757322,135079686669753426,10898427788596357,1034346235050469967,1011883387309519276,723139673133931981,1503024705],[208435814296048988,411749297685624835,853889375024166399,52284873067585889,264565154640764272,87516388759750353,218768807488718863,414559160942245906,4312],[913275090516736164,295846381719688785,1147672612789797213,205356363577427724,511714046669633497,1148913826979680818,146158008961278612,742545090181261638,289925641811501044,257327868339765139,605910316],[52527574098197108,318695693582268834,987314360829499995,305355926564058615,945745829661148862,1100955876490454004,4239902964259563],[1044864992514044398,1075937339671725964,996623349131421233,318205606983427546,223852650759349577,918923043332659424,606342149242929089,1328414],[296768558009165895,1070358323341905368,541484509210116409,131608685214412937,178142213115114876,209965534825317159,2336],[175950242308667433,610254051318253118,574095933700685659,1080955821457584770,956363753560235541,948798016606034489,845314785179293513,4],[510159993622607965,552794688063124675,1064140277269394683,395975358182655422,1136249368181520324,270434531003435340,670018471775953650,668034471669233903,4626],[357420185096787815,530056897070808530,571382897999945220,866966153549897220,180208017071032001,381126950426399554,607480027068417953,949158509498757590,16],[720191084059959287,682113402810724535,43352934256027809,1148735653500416266,1102727814991895138,823578731419562378,907108754771525422,27088],[796468644359784240,429087510822776583,467831579036626666,12629932994399793,376782235238757449,421978327303781559,1014490549843286385,682590571068081926,98813657359],[1144934969555416352,50792559394339684,120489229368339218,28152654647477225,520133716074106833,476462205823436896,540290091696691480,404953103016539542,265944661790071164,2789295990793231],[341988469614608804,926315294848381219,541037074594995491,611977456046925063,352055089321676878,89782197694201185,7270631406843559],[2917425260294677,401816050407354001,585360323423867361,167668785084112267,1036127990167337554,1041718127758845066,704393782404737283,709331521516600665,4454],[86695004015931677,162211804660811593,487188474086864223,1088760984597487947,229722058860370999,780291942971608580,157642715259373819,466],[1124081841364194844,809924241975353643,1122023959218259138,225223160038505838,555981173927114214,577056736696227813,231203390001224158,177963352291459251,16962],[421748202121261861,148896004244609653,290605026522171173,1101612084223013732,855524065568522451,329478104999373354,1029007875555838491,21231820]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C7 : Array (List Nat) := #[[955736090238702080,1096664847533120485,91109718691976916,421592067006469017,371749568189024388,747174646295761519,200421969137102106],[280099831706645302,1091551201396132848,772607915961849105,70976179103929697,814898198281530876,201996536300463517,951433025995598661,18798957],[1037228726155885831,398652684997635965,471091396408441714,282672758839744187,866529580618286463,850890806799556159,30451689326],[1134771370971653152,142961123710580615,477007696808521215,846354797870571268,133513904602596077,884977485245997517,636808150655143957,183442381507419836,891879824745169896,76],[451400088896704433,350694309982367654,563391463332969560,596038288558750334,995083028639844077,186886887191116095,8532934276],[700915395248596557,527946967219767781,730878092170765436,1015647970686091434,131315107265234915,529575131259656062,336315819497586940,909846144807467697,72495],[152713388176799386,37685518127201469,104386337315375948,490371061341030598,117185994216431102,1102826493358029334,1078292803124749014,101292170280094460],[570019334119591939,57918470927607678,155303590985889593,453040585865017657,157482621216954150,218494803974734899,951571061493983333,1020501193992117685,6],[18391215424967828,721467051340791386,7002157431067923,728582876449484583,160415554566691345,348890847896633207,145034127],[579516691659452350,706199132805322818,592541817181999936,586198732104800348,741045225698545190,1029236924693477041,714560312616793891,1805753366088],[327559058099351530,777502430234061298,1104143692560250629,929976584212928077,1148217699570986199,121414354279250218,412388720966183152,18066],[734455119564206560,966240300562612464,998583777976687626,427207911567779766,81653140242592856,939312644509070579,26372664131566],[916019404616559924,728908284448831751,896901941541851127,546710971164124076,410944484197637546,989579101852370383,666529807397968669,397665],[765731577871558979,1088945769002367280,486856424137092804,673860450167355901,705220538715673512,682945607791875339,8508547262029],[463838224364774820,14390122022483226,1060919463355779653,837674083248616501,404570409469881678,548599683378212050,1],[101261908332039078,899104113703264789,177290788982793567,599093620543350007,607773871756490268,546982146725428697,1886060755284],[775565561866606958,991825234059606933,485344429573121634,602413762989886042,296579373241254997,226845305668012509,903935835530093466,481956966639],[1125836481482165014,914581494155644498,61250438704176062,931526422656112910,159061632203839174,748117299879700440,339269948254537805,93504417975524263],[466528782479723849,529686429510179379,438217215431844571,910918749683569960,513582532457705539,67216911079189573,399723606218709711,18810602],[454843597373036781,164519380527521744,984834085262929371,307893148335203977,882961415889903340,814448742250717932,34544979693697242,17978333002267393],[1055476364187838382,713628157344096100,406675085669305428,85650746484071329,1106987740268047807,1029428073339852019,229642411586734485,12513189437483099],[929109713877688638,277578758686743155,83660559560662205,283724804885326766,734735200546280559,396030646798753859,2701529370918231],[815484420524104005,1078072288781129458,1031941048988068080,372702776435868017,381718440646784378,970240444122456710,569203065035253086,101324283791626603,5],[807971897012917528,1016489990320538650,546870163113893265,132623642910526984,1030316120929027398,632122441916157151,883879151947]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C8 : Array (List Nat) := #[[1073840714561827267,1085094072015872792,832035490500977686,591350575285589894,54254334630124928,787917892328871038,438034672143921610,193467],[882074837427425179,977145832138517362,414521858138680415,506860461927833265,1093315858818366394,25045397899334490,154637888095514829,223],[119625992368141098,1135226992461495911,580612588681254471,749777248678608294,338654394190440057,310162583040830288,784016458182458815,824259372254539906,19425399229463027,272145498544049850,131173792509493436,793048716159259834,265188211049],[451620346089377655,1040071631124076807,590402663021519384,1096544051893390292,966475848183192507,1101372345740587420,684129109106937928,281306726699675900,2],[953743444130444652,778655959675796788,802077983399878367,752657834252818488,178064407384462060,31518338137915964,922517691856101829,127],[532011964275176436,781725825484295880,72232783807679764,374479495979955887,781298769937327628,736044339714852070,964776634749036268,899140276082169186,531525984721329689,658888361592568563,35046923911026209],[923820166798305755,1053355070799517109,684838782449311559,141868297023309987,380890587468218108,509509430742849915,333476467782519],[455042307407302114,28214660885445476,537056115767718899,264227953812092619,579859828483272650,1068662923154177275,255738947123590063,4],[105636482866065266,1091599384987628623,307790669933819649,611851453932757965,157661647159764369,961274073348598888,735184042743620882],[107125798302070300,31872190534250285,214141230921980989,110241614938864938,536593797755499866,797726112192673102,436443262033119122,31711541027959549,12156329989],[608554435735209121,1849741935239890,13294945011812659,670842460729795228,524409790453314609,512751754330595173,515660],[144897339757666859,828751861457725803,17851608981274634,126501510061434164,246445409035869262,815415733439746556,88641],[139289074399466816,279328713401943045,653548341722702713,1044950354336830374,706214273156589170,267520269924851955,941899662748606896,61927890],[1022478781727694370,759052536753909221,250859418468374047,643473980503400700,479214416708550703,633095954251004912,1834052178726],[795370760907741809,1002858113513559490,594615179780991599,1146020974722390377,221987830938324562,446967891909994227,59230638463084],[43785504228828764,750286298537244247,116692114507869802,702314457082346171,504721343829414324,989806180271821843,712716786167314942,849930757403098757,747131],[352359208225261870,717650823435048814,1107145620635466453,850046995770172493,1111578174335359921,767471026877094816,688483002133185350,174857572618385080,41376753117562714],[947594094907658084,703774380609881385,610285823642415767,976061425224316531,653585103938941738,1025019191101608130,774149757196528221,187897933865460167],[436854807033940455,499644209391811044,543803770653293947,634594899778575401,988406575512078749,15742108883222203],[227061405465589653,268022630093076433,298401885763626345,465360451071571451,271284947924156561,734604113948064624,952560792076811434,306505233597377276,7],[923191636971307296,1032523108524120376,973390529790261666,686670205203946542,269927371685622272,1141471687189778529,407947513034834673,24705431347955948,103200910],[121775529275497464,755867126410782919,406656728517369800,830283652694653697,59715118768217013,592162490970415646,622042358453855908,324656021884293275,203854382919655],[374377517661094545,789155512044075359,154286977798389680,613588350205686931,40229490399896382,569628577113572556,173196567263],[715165930140637032,303473798458233286,674943713220886517,469238957150693178,652467313400397938,344546867732262611,618465608959855104,315987244652874406,6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C9 : Array (List Nat) := #[[487362452688186146,380591855966435412,539385478413101578,756216785478571142,676303699846162179,210431933552708700,787394085381782797,4772897559],[950730493464456790,373750496715414192,649998456092745776,1091447123216772728,179573341632040856,926624497368380677,868873834143427142,85551790886739528],[320085989005451571,1080866610910030286,826949123503147058,137044340460139416,700168495591505401,195783108370539601,160435152573971295,2062317],[696187348911550914,370109879349497476,193721721780194328,544047578436994309,885275155675745152,899136954538505133,161896329968401],[813291429647606469,686865933364934566,506472917391800479,940592764719950644,373729839266078295,615994273495420890,25432988],[460480873571092162,953757611443957235,1107732077415160537,181656523748317974,1047554287888232525,506704624206102265,515794316565667092,1021633359777747913,542750695720596754,875305128],[576746879455217703,736295380262451460,30639325843126929,998035762889861403,426462698011476399,716288988661168869,1038103427558251446,9887754],[1104912540272301657,771731357987554100,715223649026203210,537011523324211045,909250669909279591,566091735367852066,640293374883444092,564527871941],[1055070196665075523,1020266535287016645,1059912881788351968,515613125941445526,103925587829652830,124321838365073098,940106562],[875741455323573304,274455293497329700,547470170616899293,776577350315698016,1136987327365324240,55965338306056887,178319179],[915150538570783665,181687101347082021,740743008376188080,33988042285361985,222682559314734113,341861473686681095,48186092415137540],[1068089608408827035,937547827583028190,751614002463594463,249359707444978593,361348377723610488,786468478331813102,3597473535716442],[1039560748055883597,1008001371848938455,455885858818873017,154645355322093676,206533313209674729,775305798804024732,979677938233425050,714735048493275458,828466574739256562,648288542877811580,77410059],[658157550584237797,747960047163708376,274712586288157535,477118865804822725,1041795502297714023,363148737173017262,267447934932078544,639523036722739505],[782728762544950059,638724997417185829,377506367617652956,610253189815648663,958509440840866018,213807761568088687,2972101640345524],[1075077987492480650,316577799090373660,84186965802672839,663012266416828455,810715291721085088,415906757180503380,451462799298024603,209106621626490517,900233869035223175,118],[1056056132962776676,57230429973082705,681900973623741533,1092603202688522744,413109497631105179,147164163187143448,143675982941836122,320604],[653705358158906244,83496013206809048,849378582664660168,1111218915444656805,246475425251928701,121773502169584593,1179411533736879],[122915364636145482,642296850853050802,589938207596657213,879625400633545358,59084219708589405,136577439164178125,693229180051606937,536000548346722192,1089059309282540633,980084555793637973,164890856171260928,96],[516140237594932161,671039963313259703,780629546168061323,409060864238410410,747124215786978421,625855759544165319,507827394689319522,6],[352612742862251702,79773404317464654,577721479006472900,334304893935828132,136268756640306427,1097992344163349014,529666028436343822,147802],[1093776500468491308,404573695610308763,684546871584609629,815849063103813455,9092409823599557,687495564051749013,284897],[909854994574133451,279495004543019596,1113145835493737744,792640676560761569,729743173682529497,228215267060885605,480718246729296657,1056324386767885742,33629545653063678,1600464467],[984995174290592148,325001839613975786,531094709190097083,981547972925980913,543666280914380780,736008282591706509,701872585377563093,3425350653384508]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C10 : Array (List Nat) := #[[720847517141603015,987503199135197247,838886128891585664,519426801026781512,625378682316169131,357069730163366630,918377976790364583,2793745],[273138930952394311,920776519785914817,308150870327877277,334700285890925983,730374968587398353,261246150496729473,843331979115580222],[542573634687272905,273065907793954503,596976133132287174,769480748688769893,274270709901792315,725876637449033010,263224230119260500,735696723344755453,3057951],[1136050134028547691,635288662682125258,482569537829410038,639855668968534955,757536368333857809,380782545929837500,1114851054134892075,377423212956904955,5976],[115330778430427285,799906141243630795,301849515962762213,1079016501881453316,396328029310907198,274155967638851011,950363782835015058,61],[1067306435208456204,194855361660182159,149704029251475038,453017095449792604,1139574946892267696,803561376152816996,1122422095534088304,39371906469],[622902630954956753,63533269428943602,388070490626380791,1013157346842431093,364403019345904065,736561003176046926,226999724126273670,207174978744609125,390],[477681400628800115,85467175984626832,296059735104713719,967960622867535427,589233247805295945,820629499887639580,739085897381662660,991396911582668568,23580],[847671756655961127,852718323954101768,218634458592181666,1017670532579499198,140469929327912720,504349673492326838,235590232741907],[326507769883969094,273723651753569137,26973501291123309,258807180691478226,965736860280226413,127299483167119239,265],[794253493332488152,29317199028760151,20645295485716446,680259446791642118,894120357923155646,158293233816491653,647787309244469308,103158590668353758,89],[381945490323262798,1148619655053655321,661880308469313962,94237144544894253,25350722516741351,488356479062719235,1107241851442256904,151679185],[723540473308231069,997964788946151929,362181720520387907,11764260774000412,455602741338482522,907857272996517440,317624599216826247,813045645776357428,1],[971451500809602224,108352663542883935,916065562250194367,279652694660547842,736240706634910308,432373967030664683,1104084112386508683,9],[514423070812786418,1063948304977578346,204765453418055890,465171068409333206,989362678352273220,678824975239704087,585863612421906463,761408890794903511,373988080111283170,1031084133],[539593880461782915,1035071064990497203,204276335445250107,666242615108635596,1044179299648953592,418958559024725865,707221918134235082,639362909291078],[457575368070869842,640682007177460218,160062034526411763,887532719639360595,405537530309812026,352110826697327318,899282137877083467,301418631699968654,424299906734747742,1146],[335915293294466699,397346882404562685,600085845921628983,659012076422410343,681798288575043922,745557437661470056,499549934042577792,689814719619009206,2373838],[403639736435773436,134667724761844352,406811206744949610,534067486479347016,836514846539232980,758741238027987518,398333867229936751,764721734208140002,33959320],[812254183308734632,1129744139948745046,625189541723960971,69275564855236961,186362437290727251,922664202709580517,372901016753803027,664445705268590767,557049001],[660973662218996052,428903355361683623,847813951680390209,550302690218178536,1074385245973827197,222574978884950030,255007675410710630,4186148314],[288906332921328562,825917354642872375,180901950946038562,71338053999409623,694644326194365601,50711664066305971,950348569727035105,9072420460884794],[963950472419697725,331184274203014103,295689354621271479,934016385871478093,194655429622147087,1024864001290708086,374857271476620573,21934867543052598,708],[416553904380448065,402447025400843303,446433998917146556,286642111804439474,897745976627187175,221106209895846481,893662364081744058,1044357179550155311,361600622484564762,6557171446]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C11 : Array (List Nat) := #[[725825584515525929,934721918813186143,618184748330042034,987294643515523071,848912904887917116,744896546165441472,503010997520864773,418189694731397067,644555377949355107,64744],[374702509609144579,1066852709248751989,1035689335951113498,223960262999402793,36768064177137431,422215458002598726,751313981396806917,3738919620873],[706717847806557887,395980876873621941,5798982238399991,278321226480252418,716845884885436651,33179431849403510,722290107285246600,126750748],[370149103380802724,19938324385522729,924901157173250018,727400108910801820,744665122801541156,234067325807069343,722354593228830769,73697],[305189520309179698,158795525202543417,193746126536920209,809520742775249998,51944500661650785,639218530290836588,776585497423715448,238044742479417039,164018989947146869,2],[1045113169235084892,957760495571795667,269937752221341957,134085024805243945,917421592291368155,933239734831738896,790197313895894756],[36049070319161009,471204362329178546,1151599617229422746,917111164630342268,221926695372324764,825783707984782191,519058705489729653,600715489331311703,81438209],[874316288857776732,38057290885916372,1074885938277444029,115473766132077652,874076684241210327,758516656065387873,12703498],[472286351884255681,527930526567927620,714956497103487134,689850169383198309,422354031888297375,61801458542845183,300006569915935193,83931],[850332566686745135,394044820860762575,51839197829387119,543234245714442773,1061620460605669376,1005326902876590444,106131554755239],[806659995714946899,269828755167866288,1043004699996022450,89723996626779252,398649360401828505,803579073403927324,504563669884687372,665988836575605132,151010],[797485010119025139,151447900329897663,64927138550141160,405543155051185651,533723600013314552,529974646824066349,175746404093113658,3077524600],[276013001622338715,745549488320995204,998468375330194746,1005023686892989501,21695368280311557,715786128201354510,1115622519770410319,1214071960],[1034139492844913706,373744945631679047,470277940752670859,657282246136018627,1113610697906999082,81572722528044797,515003121453969539,14349685],[539302524091558018,1003617359967888440,496909057704783297,353764844854309920,75263322654182778,888602576172024539,1130143991740012740,300769138834792653,30431663],[555181440445831957,766039473407067392,621273034297719670,730356174960454702,994410176663573692,1044230094764126497,782001486575471613,1057],[491234565130633686,147861923169445994,11590494787494048,925416640513460403,563423616786783999,903812929366783091,859927064880080780,39723619340272534],[32662247041696396,154006244784532013,885593363503447058,597171700768687174,236049454025385987,869926916347074229,475213673978219905,58019508],[561916575475963405,744945990400782025,914913768120017982,453531521958764811,8594483846136062,520846204793721791,973339225945724493,124671740153857938,857178851760093883,35384173094],[668740441591639833,759577486080103565,1108125897507141925,555002440594251844,867511996541311214,434950681148373317,894931828886905788,38199],[453624299792783553,1088800306621935088,635593668200845502,29158032085604914,1098469276383937633,713403450581000160,517110220901309170,207718384388784561,12890133637112],[328564900005986684,565448073146949157,1061601660293729504,599311944639117366,553079833162507574,593055090522730],[220556317776118368,60753439525097074,492236218431446313,212548166648961349,400468588756830269,277929125299339509,511359],[258869623390864132,981512624709023837,307356917276076210,1025388176632752705,41240825807874114,531362185902847406,977446663528315451,94050]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C12 : Array (List Nat) := #[[612950983224833103,832857575772880726,806371248438286841,131348457067568325,610477499854582737,406615142119204335,717547910184646650,855996020498700108,1476],[842140087632068788,760778872314533319,851591319866344250,292315999391263269,194702030978803740,564849257774113078,594090126128378618,295351248276892214,10],[851915314763268745,279411511593639940,498822624794459980,925808838711207194,520671658270565840,537179167363371530,1021422351223998458,393005],[226088862925415155,303965955072853032,771328463650815963,725573375325517162,186817821628006863,1057807553064799591,2],[533557103218759335,641081180318535754,1125923928792673405,194905051064502795,290932523427163520,42994956136118224,671430499121914801,1030203562054699665,411478860692114946,101239],[684701525503416013,799744228131320781,864703586550494853,982664388925775486,855474517128089053,1063841219474731987,2070799111954],[261496687465521142,1062346017524476251,122743356792222942,796652004827639177,703743678338824416,7677980634718],[1060390672662958050,834835537972931488,168656322393819115,160023997352789945,414892084232114367,852544259156937649,591746564178757247,17899970237503455],[259701767306501435,635765452928146884,1003906699394224256,916066692354622174,203941304400978276,1756522186290513,176224423205088410,105506405350711639,1326837591088901],[475591314578481695,11440095062248879,557209471321798142,382016741181531054,934138394425394995,564882982139412832,49056095549983],[504427539097381104,435242443363181488,346194515044415621,676680491743138379,349527597566488841,340425679710665371,18008369],[930165626092090822,142524272005077527,835564144554278985,574918035375010780,94591674307304401,665949607308645764,1022451372953354181,1120458252854687926,940151257628753716,32339990374],[714944771665093354,986804539036071567,483700122364522804,579392902193915643,26844000051226731,674324831474059469,660361836732343922,264560728570],[797250707901655031,130460398719612454,312563377229473475,19190470122881498,692924943301646237,1118069238728233606,257768683641271],[795548820295904768,345135470575895849,640451209031084834,275931841597077811,1131601046515501279,541109585605242945,1881439615],[998179052099155150,766943201827639421,332785341759528823,762383165382655465,659742152800951522,132384492166572912,877078120036558388,12228],[568292911619085015,190789656055829635,390494636409921152,635628591577194247,307156915406494762,403033085401523400,851701752673713986,671937080672080],[495039076719313678,63374305006116779,760641496863334181,454797984263927188,396882615290798868,494537911973298766,7285520947009175],[1136840391710246839,934958832380752182,996111679132948205,1005050563660638488,332945256812328375,359860839413521653,183939271957706588,133968775245215],[537434958873797638,420946834338181018,447120918084128862,1024938777565270023,470273485710398398,949183497456607142,9752027521088],[137943854072832772,34167506942268885,322034055558897012,122113620065221637,846313793223584023,361576963000122404,1380202426],[613032127141999454,732112034443408017,880942434010472664,779861632726850688,66218619748795683,900769540293433296,38766676213675],[100171599809856160,33798910779074988,24068893003725469,1001558012936462183,692159880910994165,16824461296046089,260124104607],[27122334250453778,426789780513532157,602434338840797853,325386040311051023,783823166612735448,1061452261446251413,23843308597]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C13 : Array (List Nat) := #[[301946226280509612,886621627891208123,685522828585002182,674490174917468446,13611831540664535,993331362330740099,20145635962069988,1373],[124668447559838751,980389017204785103,401174857835001925,820396774545830468,483950888185233744,633489359816030320],[464059826799458705,1070990556830515770,260537267173225390,268345584167592145,546368488511004308,276867093072029406,371025679149028739,70810313488497159],[78879061152699982,309624159115070841,328099636325773612,370414937991331156,946360399978840517,860881438887110516,827488701324695845,518925838278851],[704843987972441668,459953028058067533,291800983581400456,92573669025552107,810612025619043433,174866848047880087,53867256981078150],[462949698265668720,320284011630507992,1015043765514757932,25515338086226745,382655647378961560,850933449644486422,448554851737887198,284635888828046020,980699156],[270648171373765819,59052090438244175,442963857325613207,820357437636770031,694255557768460267,1063475240959537562,500013519191135178,130269469011351382,33151],[925838797782634065,594340444764424889,117574510852700377,1106912754499786392,226323816203864466,20056925704402205,23326715538],[154756200160608485,218174531858683034,1092357457446111279,497452735627109659,721422580068186117,270903463310970652,1146815551991956782,696892575359],[759659313767986472,416239489288208075,306048204964524547,542806783026825236,727035647554006556,129000622444602828,977286988821132792,300658328914445892],[6326003138834434,766746950136223927,680044838886107315,1036608366843045434,384147329130063588,968731755709734468,14406486818],[556196850475026102,583330388674393473,823308280713416918,609589373725226373,1106152901341006751,278612316256872267,776993379983],[74537338812577694,574528092134183766,1121543343841071165,795012135338893516,405548269998455503,232357729439876292,95895],[611903449928167946,1020947478669120517,809388403736502484,1090155008423521401,506199894693289969,863593747620234628,734478869691852165,53],[870187375696405677,1057896848886587516,349224620858442916,782251580333195949,955316592641764953,829449567913381550,7005060629277980,614641079606227031,381862108709623693,2466],[159694520300710793,468656575174811369,183882567056358353,582568063106926145,270430429616685021,387522769333558296,291730854824144523,817652479645021547,43106754140839788],[200900420822148602,678978732966778344,265409350658292450,823892851359570113,386632228139725832,848794989494498947,37788103567517393,70011],[315018028392292888,562239282038791412,578650756602591049,338413099724754262,1052013970631461384,626345036604225376,565305232325507730,104449511147116],[169197123982829991,198626300993295594,3847961241579536,757376080037549748,1134520085319371359,905379672313399607,29295204514025601,14461888346094375,932419966626894293,2347396715622],[307322380192901116,403647788594662885,65541126445918339,225166899242233676,1043661792654729064,20113316033400211,696178568040640554,79],[505307508020724587,577838535484347478,16307162828093369,311054815830786473,34735325770660805,1108776452841300271,776576665836709658,321169264748],[273724746519492561,75393386378293070,434004195299037670,512582928255766298,433683357105425264,744267308523990782,977960803939481414,1012860791010112082,21672],[933554851269681903,994365621832825873,428227069933558612,1072877594024202464,265045106667331388,1090290074862840759,335960881044568107,374],[673856117846690395,518667572729383575,1039078437725890008,189235250028714720,911720409800226619,2767463629523194]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C14 : Array (List Nat) := #[[557531186324875930,678729954429799013,433412185411918926,810734080956597394,334658058484918486,300021091055341992,494554928906562748,14713004947353],[108581210963135061,370622937185725390,738744020939748846,6051982656425979,180306231256379523,520611457827985808,382260084587818770,249095671098043522,2937],[220157385892013299,117012021002098152,1663394356388840,295929106345168734,834534092284618273,177426699494697248,11183345607],[755544043042644917,1133197012942616296,162644021266179078,723602018636868876,1029621009053279917,406922333161860209,319928863212145853,318],[1129792413486166927,808837330325056966,876947944338717547,153514442504095358,256280546596037048,1029322482316500633,599553521012688173,3588872693],[1076180005479168984,355539007048773447,559998081719106951,1120577143032874428,817297619968626082,949293628632585498,459355777601232,1],[30154196217541217,855017145773504494,878249686647754563,424056262778310024,653355099948670344,650773688178062396,394603202131415874,821095548751221230,31056740428],[198341315927712619,991155171092735810,744797323398775512,13974943941369923,36139950035649845,641030465833081900,574204847314734724,378292049421708069,104649917],[1091412319603458799,1143761853015654479,1061951467177757356,216995048515400347,558000942220713009,197471081573916244,731944610397495920,820186847641404293,232542661045220778,759222322220727568,1112],[130002321861151582,709656732547331247,533217238333938637,661549312726679371,706367746939319632,698152863244427662,688860154539213419,501811489915834929,517461946],[627550448436963002,928490157362975472,336017134445195774,514487341552137704,1040017602600643224,457162846155098844,11169584250],[1025260413442543716,91867634632303777,431187835818719444,330205505137283840,281899303644068189,997961679216110011,3008119967899312],[1148725774600914688,349903690476100047,316616729893887960,459219303419126783,662645626533272446,1089763957898766548,413203351232505979,1128217950080448876,400634784031973915,415754928205029536,151489],[406248614791499467,1022209973930584755,277056048554280824,192115279878686531,756726092748736883,703219922371422984,908841546445108454,28],[293208027776635206,1149475982894746429,345646164327361099,301362970582435758,1025097973284847216,862230217760162116,192661711632492747],[414463190461181087,1110997024588980187,72152580841531580,566152295330414342,40575580950879117,1005876496127570814,326217512492077837,3052705256],[553969200891905251,1020897633426884204,263975251459523286,1004250461914416338,811150529325162831,775941126388059832,1067357097950087893,3128999],[640296933225941645,435063295118295813,942702574459380749,374724610868490119,111295092829101080,270319992897444650,554830354633201028,142009016941756],[522597696908460101,929555123793084350,856440431040656138,138037019464578181,76713024120842396,221975888572010305,20958741090521],[136735612423527901,360956747839032519,400819390289559206,44385321693677916,477571940826595028,194004100297414937,3897897584495],[282624126412162830,999740968242357437,27703777529654944,18761219076043730,428681421302387089,150716955408841651,41972940734426086],[1053949346829958572,327555382922046138,826246582002486557,40955939068523495,665772632549062840,502101049123451069,560368011607773189,1024],[1068911272877719780,994607419441723287,952892375567887460,1075487393074231733,888507207917619766,1116614453852842417,875252474361408010,296724055583],[623464037519286606,428569282930248583,825768670728242910,304815029713600768,771126993353168475,80788621927455019,1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C15 : Array (List Nat) := #[[270370684212339240,547089264284129859,860869906679148395,915074454592270046,568018403954731705,270369277883592177,85118197325125931,73849],[55651155776546786,343489759439018125,240215769342487669,754565947089592868,449792376166243032,794590663686779356,583836699676268570,2262144933],[739367426137892113,554408027843452772,582530432446160377,495061871693022684,967965052301709209,477538459371565589,295294484032489499,57807286073335329,11199944794],[328096403526324609,948668354410889159,189506135421816389,895459872968503164,290790089142130548,148760073],[248935985088214579,424643052808520212,1002486774928895677,784251006297512943,260424372194215798,62508735687672660,815941403931369011,3449161685687],[530050443523553199,402427442105480572,199284957970119902,441630076127244085,581850055198372522,130317706554758061,592423833843225763,575222535448165430,669048781098567],[753811591985951974,135559488512328439,450708560006046333,388356483592402547,986664320094320518,1003518112783878156,460730561580542183,304334876390347173,3127924370415399],[1143675917516771430,12232176735454715,56311110961382496,505997284880810766,1073406222416695365,93342186893886842,710176691458610091,972132138883122324,10292351],[61403227362267080,560422979633848426,843421830917669015,879669102874776713,152976118587210958,4986916555],[733042494108427801,892315286744179594,1060287116935694889,83192865965501070,929768140740470352,215792014891806573,173114027016489464,1926],[397182109620885536,380321331260053283,506163647348260264,95153219467714152,412595972346117161,420456629187178730,377525426071304440,76845],[224416753986646740,955062005911564436,57317863138125262,441487842420300510,502591691793393754,67908213298406273,852109736599076081,95665474855827],[764898424792879214,287516597629962581,612516251635134337,426522398694475047,1151891999411495713,351270519601096873,12447898155],[906208181714887958,502585202996489525,369125951087633825,469242804169112023,319865490510229552,1071531990320574706,25899],[272592452022648816,568852894858333795,29943353305454314,429719592803698728,182171288482812060,1002523418465185660,35],[658858592467517273,988302984328724676,839699200199716408,826280560591896582,914260056026832256,206892505948923220,955261155727498637,990149883029020686,20973277],[575464100017614157,731386503241802338,718059725798332798,202342162326805888,233210312885994744,561800767348743137,31186080],[1086223897310737813,508423163064940819,22595478956533141,430375189193590997,1060433052555385933,912523219371379575,1146484391884193910,69794],[22995011097841698,242528381980771462,366085314437094052,816652876523016740,272035922341150174,1345482893267788],[318931534818568213,675669655167173716,1031391067966362844,635900678271938825,256333050144167402,378183410704274422,323064],[662626980221789983,620010940625096975,1092591887913133378,991286283874694160,856157878824775307,168933210405134775,261973376590123209,48957333],[1115802814259696214,415848606633626971,304771496223963750,1125264838759325612,917568533550411730,182947112873328203,648305308693816305,20728230126206],[922056323098199668,871966309554818228,710290382980899870,807855222941837687,461992697323417146,301683643905088808,454081613575916948,51349078],[737016910258707094,393352544476804979,371537246674095829,50716859972622163,204247417323412185,849375372621986227,663765561610680418,6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C16 : Array (List Nat) := #[[1025476090630895961,1039947186163944049,124066590979199820,609160197703142604,253145361668060593,129280080903628433,431788247265758623,22716905532253],[193545893762945113,672483207752338150,945388097110189622,431222243243898066,1091715872676257573,633880623838830803,1622347856],[490646804944515404,932056802626512071,825749837201111982,681143205304130578,182309455491955290,424518569784681246,1024825785927310217,165825089108437],[777848001461424797,964370744242547049,851155077114930005,810005710292062561,279009476331411079,804339157636661886,955667936921348065,9294],[983774735268884138,232362828212381742,278683574526066051,995854498127625593,708195612781871603,1064519977265799925,82422641492],[946386227855590524,223072785130789731,798693094271302796,363565927692385930,1137781644792313105,289203494912956934,298915026960451902,84556478617823073,628998658904064353,6019898173108],[40949892905304918,501679608277023851,897193812851332383,200265467927600654,530521200756073690,879656796986967000,441447162012416438,923252944086047354,125],[288959144040410260,603007016264314625,1023433485268345563,1015264163119385462,52379087148083861,737614043533144034,430745293675918803,807226878951409],[907408535108374957,444710289763150872,933003706190855735,361607238500971169,465211284324334083,463511261523708829,564130708700881521,833335648120281623,38823270901336],[110880352636186670,541783747830912828,645182228104685103,177095933979833377,552413471538250156,263718660168522233,891940129837880742,1722],[666373107067924286,657319589510551364,945635318949255348,130528165164760290,676238140319062012,178217112101767012,1109088918920304526,507428683397705757,664110293293819426,651248014083903214,767703366372338697,198993194482082895,5570935047056],[77379524047201422,16903847425107070,361681622103844964,384500538146321795,327445955827810411,1720552848775168],[855847902341606952,1036017878594821326,535585661084792712,132207917373634400,795250617269039329,232747026485088536,9322403931106],[947518428820772941,558812988014439767,1112699967693393555,387061999202621297,953882498851042156,84762649229403495,858386],[783479691293506830,107487285327375450,524500968076388223,1037370055176480294,375165623686841061,826434456280134900,221220188727678052,27795717506759460],[872743338661984982,388104405839129713,282707726867593704,1085458045851471721,312640916992453069,783436736713747170,85645],[1090453755833690326,167118058003425033,1088363679461785981,217164760774316202,763888672917304139,14575103959588131,32516680067143563,8133422546383],[696006115354153736,92606217256787253,822622692076850408,630825152749592747,623010918303370676,566565956553800571,788377762097983196,686462936895337042,194],[118529566630056956,572667114273880602,397331399823105455,429116679183504109,925139432453311794,563631241960906782,210600502562152713,706930729339],[45563951095277865,917018589630702793,1003014068941824826,1073161931365314136,562160123452123841,1099651367257427184,647153689150239206,959322772609594866,208576121912622],[621203176974461331,1052157837482006159,677799109627197542,1006593288911612498,148304978962066243,287164613899854054,846975155115580605,59675181704260687],[784296077747612919,850042587341068055,81163510492276242,847990886595343677,898025541650476838,455140891985023912,2630583577],[554065076646511353,182594595345739819,606983529160008402,1028271796501223036,637626829457416608,113044886647766996,97459359677760052,162855465447587],[806458162743527124,275867018154674842,607071378770934754,140333685298581347,786142506285041661,735664852898346510,378700760361366622,44611832799621111,894405271295438721,58940113601795]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C17 : Array (List Nat) := #[[710665079833551829,619632732780375829,990174921278447913,436860003360221302,357480204330680267,1051213665186364779,5],[193368889312654632,143977739961347657,1111629941655512830,393832737179186550,289738931420989445,732534333512551032,524274359977851381,2],[327474287468431793,717711730052691733,737665216879422091,131803916635318274,45441948165669601,379087738864309267,29141185846],[952953337508098362,296925334893064333,1008138946020989233,570337839158445445,461243234743023751,8771713223601702,758866021],[344710596744138723,1001595330272584358,939454316073732749,899147469024630280,752314197847344580,822622744002933345,98441972574501193,32451544554346851],[976249812994834752,223602715741785498,1147635463695106931,844577731294576621,131674295720967813,920840116004632974,1065489026825564946,522468960373],[607658758047161780,893995729530163309,1020839613778980440,345040097164022042,144084818205546829,310410272387830370,644180196464836236,644836222259140138,404616572740677786,1156663034617513],[867137800234268057,322270781315395802,34104237782565026,632907183758580452,274689964777897695,1103095055756978663,75689449701029959,767447517862010805,243101530588690],[893935230934937552,990176045039337384,599668253140876688,1014587077296195417,814306553283414653,558139507252127636,807869644633562753,77481304448142798,6],[931449446984618008,797134824827905697,448751165024918203,926364908219496056,628024659168514281,898091413331772475,22273748001515472,387809355597230539,8],[1039272785050963871,866984981277351129,705912971056102027,384247193455351533,810221859889791378,284439978578677427,1107347769891074841,1599],[1020529328607434986,818783531350505530,153389831136629866,750689320724975695,438991628639696064,317774228745129802,56349141381769178,517939195897114265,54734021549],[418967443155741605,692861623281393410,1066548060840791817,427726712792874660,516646942886761351,211781025116413159,175924109913747844,5273786],[1147581677073318945,464336037583072616,644922067235878813,453029834860695183,242306770674245630,429445975427636321,512607422401852712,43170],[606341210834209469,662622620358564768,431803227787542801,835537889189659750,93028127695821275,384752666891139],[291043548265357587,856922356447823177,307966062553350750,297913190739577850,438649818369820582,176021442630342112,546271089067298481,101583297490],[963594927440804710,25714511440341649,390687466663931406,748529056403104572,168305626170938177,399053418240820122,1091295049617212407,752827382071290123,429889988027427434,205771098038909343,1114455091638725562,366741728621],[781987467051270227,591271410659121786,846396871401250547,745095162290308628,243951390804173500,452189837002753605,69278],[823203298595081261,390918647926694836,1044953983777370260,422822888853155686,409013029511083035,846276044887834758,250542592159797148,3030870460142619],[576211417349784316,216594054742657393,521249015467352187,200621399363959615,504379000286865618,164394695662982745,1138192794368798865,3993307],[94190093044905489,581367665519084352,90764816453791206,3235949325309450,838760733051736255,952138380472754712,1104536157165559663,1527760768660],[422045173296803825,434822286796450806,1088317431184630965,348356404574755904,323043499155391046,233690723609741521,15035071321304389],[716895187569223964,403921133678350331,48080666798013547,686145192535398171,472020752430050971,308614830414623895,23717882],[618726827794564937,573993996255740742,95960833626873690,511283925486407365,1026772204083810744,620966181834486492,730156720529379942,271620931712968599,851110561320399162,473]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C18 : Array (List Nat) := #[[767524965950190808,567343271587405466,879927392267661238,55580424910054028,709125099310028416,101452405498059985,955911099961810681,1061850260460102774,104909378287790439,169163054055610807,43432842],[316421104569661717,959441652735028050,155629857793542296,802983450355642906,278546749994163488,145260197915421973,227034164158719891,185952254],[391073920284797238,125574065314562848,946888694299769615,362316519843102136,710019338910393820,757113543842240679,249286061681950981,825071275974258038,641060383793822667,1304],[962680797599637871,480954895196338133,608435262421977081,99913146401701378,965969191787598772,910071243808735448,2929417],[1037034434970009271,970072250756541384,326259121130264937,596446083196638428,890530970969838448,804559517423181779,435808937388882582,295038],[433712105250102686,848540222273445547,977299492261333799,580199776626335870,679766367057716007,757798314853413467,752386689805890407,628889644981301784,1985],[523796157350390266,471491652117246614,831956464339466510,567235335199809390,988236775534545997,293410263218493697,17860478950],[218841164022655390,713752427054522698,768993737072208025,1147734743262839058,352481890915720326,342238226123195520,572327910569878707,103935606610411860,127],[23883629701139520,792541492233337272,249339513809287204,752611520823012459,375835415492956772,518625001190139837,983933872310420804,19477],[672908751300528822,1055814824983920932,977561112372963456,695243752896031692,516462372725145389,88123532883880849,42377665524735462,288],[765616809188808930,773157735531555154,412051302725886568,463339203089379022,570146201110521904,578361984802108891,260690689979624445,1216818951],[505637774771507226,929908327992392907,1002175383666425825,89945128721241532,305226301729051948,304777356030143066,12555809166475],[510871959400194474,456942925278806341,936140790467815238,674183854390787689,312766285785100460,757538298059752494,141803482809],[154925533677850116,165639889270393345,1100036287161404498,649249802847395871,1085507526718975397,1052823476849633959,1145417733],[786633580698327706,702966443312416270,451059398086921581,347608358053306916,543299112952388801,95966601690780136,761128548193420864,596137085056194098,687643372487716091,55032020164],[605334300428761268,325822404276839115,750142955545659775,616425014832207662,708951043183130799,91729111425309565,891539299750059943,921663321787350108,535684560677164504,2190944],[309367408169396359,208905383047118243,474283276270061567,726492600265047380,991910054956465486,633569349231215924,603491940145958001,382321880264956320,1014656198434361652,186],[136937151663457843,805752259892859288,656523479085452817,389078911604655343,454955643729124521,533787056280762204,497134315865552436],[778100963268170896,678197488742227691,1086764376310813633,354533326036809823,1096418165312672771,722362554923419582,583454432672327131,115816734497],[493813247770393109,375530431201843350,715736822342803178,126529195088721435,218119934519717984,563430615501743287,963818127292327129,482651168419620124,60309108212],[433749538389036294,245765500106793987,953683063154724461,1057601121396423820,164665026409986547,726825827015924721,4437159483241],[535912048741020474,600914343279883570,985268757583668958,810165503831784597,153481858940926304,548276143501985576,5114435962243300,199072763329],[279379467310453270,1114560975693904161,1069984797495599699,474547237457865573,630971400690549918,549427436782983225,798793052948122268,1289],[235608777709911399,29362993803667930,449450639435127499,401436934660387565,537127838866136024,1134087878770419159,293083298751225030,490431530342386238,22500171624]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C19 : Array (List Nat) := #[[1001953474940093451,721681732262944919,210945782253677631,693549619820443517,489211903367668401,441046123237313649,4310049030],[862879164997334601,417428206653516245,267456220199026722,441489347557273322,464431384577441928,573169864499000130,533627171],[352808023291233904,160412158617392933,697712885404193113,885327543072869007,844864885786112612,337626725438625242,961928902253291633,721852368586583656,10321598245747994,619627798590312470,258452116881970122],[655502859550620810,326832904195236551,1067581546172540232,783903090758987971,73455766723859933,789471366732864482,807309208090409762,620440729550515901,182118512028022409,410573021551204327,2595],[168952915181116564,351211258339406568,798192287534171130,179237020537183266,718884031530545440,510763013685655648,403091188249456308,2603346867663394],[425583057566285731,62527643582717462,988692449369589538,798813843954114480,860926623792522632,804477695963040614,1100640673841521786,661071679573440523,56294823003515],[993090952938302298,218747053148389120,1041126765328032454,774841181890733574,84323467786792930,366617091274333964,2079],[758526252993598775,439601329616473190,774361108636924116,1088320662656630417,241423003551202214,423062006032377909,738177381911421541,21109384314960962],[912517519260174732,147185983062607127,546547870123038879,1094307245068943603,202016797990780395,808048335958729712,113178580362290038],[874390638905984118,1089352962911915894,714202173822208741,404757107829562497,263420256747175638,105688089172109289,458109023614323365,174176367180190511,797726495673803662,914335],[620604008410701712,17207979437261315,2347135461422722,146509963826382431,612048177574745997,95975688540526937,2454917908],[707754243523344794,414193271804933223,223157090194200731,780620022232729734,100020585357381091,1104828071942843162,311482619806772372,673900011883098906,255756987809248244,8003882441788],[423563112490496250,1132295800286365520,941794590061452240,357768116298272937,368420459248060646,496013992750159379,59335751035276205,845955325509552151,954],[212740608369313761,890277607062573191,279793584123074232,816030889976918319,849202300311945923,835667664487290623,97951733673961654],[147893521315074868,53312648186358052,485664685228007241,1048928072510818248,910721906580713137,997444131766436750,5218205598036884],[708505698561942462,315493082095131442,437917267036835833,375264317082683235,152643208831168120,656693347850543776,191],[30238132015822108,897187112220227977,526436449827389499,776108446301354762,675589225657465095,165613286360092447],[730407859423275161,525816082787719264,542401608070175622,920976971157306933,955066645099528041,269049269267467106,875805160530949951,903605217498819079,45327646774230],[341916891812455518,1086413422740148252,139977018148036264,371967060252058768,972624240480229621,973404831646034645,1009001177504792526,7125961712875],[121963026397199106,658641073366220860,1150789156526732182,977478963786779858,668994408133197318,483184542246071873,627530674040068065,674248128516512053,13],[148383019029240788,590256211249531816,68167767586385649,412566355840627824,205538361432487974,976699219181647095,1070336753975269748,332433642331],[413339128888236374,372840705952167588,1007019013318136614,1010197714214217484,1034132858560217177,786579278134891079,703738526273501125,85043],[400203432768982931,739303583367542521,1146273255739573911,66864416797318208,442057485472041757,1150354337035610557,236415486180],[329316861441479589,712352006049907698,177851568941598471,23185446192193160,259178440754757417,22598825431917901,10011178]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G9C20 : Array (List Nat) := #[[224107419017161135,750288578990461925,279555697093285354,820551571972085885,891673053468049669,855654955794367681,119679513895902801,58923653887239686],[560542861277643660,367165265648234137,1149811478673265328,906223160023636167,940019711552273723,100295200193091085,667910540392102511,255]]
def G9chunk := chunkAt #[G9C0,G9C1,G9C2,G9C3,G9C4,G9C5,G9C6,G9C7,G9C8,G9C9,G9C10,G9C11,G9C12,G9C13,G9C14,G9C15,G9C16,G9C17,G9C18,G9C19,G9C20]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8P := pageWord #[#[261270755001970274,743531385110111681,342513228295123383,254229715724012549,956677263476065190,1113205160626424818,122465127446371207,905286796698770113,183197503708768485,616785204169224302,436070367434203346,1029518373879028344,685673756724402259,75490962998443521,748131660603253376,1141680247355839656,626617406306779840,558782409312358816,175706705108191992,892715044993545848,489032846222792641,186900242978431705,492786089658790805,40658162444375509,73653688985247831,876623994286117465,655421036558303651,373888193281727894,866988570334021824,742533620237688942,1048177181244006331,560106814568951889,19250532240557801,984044276739283363,46804210824198209,527750924088019106,997605437099188673,630610621420054220,181997947002913040,1125988716377348926,394382634760588016,833522645718038785,952513127303881769,330791881808908373,69994589248950741,212352737285079369,552532233316408494,943188456089776953],#[386531758968112641,800240718620055048,722569776083734977,342274466404020334,435676546166260625,6282065282932310,1090233451358236219,540476846587838992,954820794918782705,722050363878240256,724144851223019542,471889720190202256,292361176453613464,133685828516337051,415863914503922008,320540970994508481,522936741257958925,48450058457952110,407160874420934961,730181384509361587,802837936919767819,143278762030987472,39250586464633870,315008469676823855,868824226173888014,309614898883141863,8696185703407948,103005021177391747,418670149754320074,95027565723865680,1029080153724720638,905287605180269353,306758454132348350,806365067922316555,30054088700190482,1041532207331049624,228276774408605888,74198447616787544,916680726444017899,542155535575046179,873707897638093152,171843328419584225,942385948542471885,255509577290116846,57323592661303996,290074070245976128,562092338680763805,733097265696650181],#[601418856960899856,687424091121683329,998658702933788864,1009256406478934097,358173473468227704,28161465215096483,1045302935122217898,340390720512985682,668351408131125270,730433664793950353,977749909079246789,786532231895004787,126651831407876426,154505170112266757,21119840727550426,355890685270174808,81896918813797577,703902863486597058,471484073654092599,255462340033870883,433956159790333977,110741993384073155,700164766780913816,494235014649684677,603214432039052753,752445593096588813,85375054522438232,296025086516761412,126287766256994394,302043012514943233,45671864204278316,886657910720202690,756572034601040145,425959111348551739,512923382546106368,84802146901350338,795735501566264769,245856350483383947,504912242083901541,1075401002197189411,326240506341880166,15557059269854566,419785591588434043,1051925089381787905,322511211123076848,162596470542569584,327493615504961590,248744233819538176],#[22999049017773457,804174888126390675,45361905643598161,36280038673376965,414783066903081863,1011772206252434124,168329999545797400,7399079880170657,682343822962470419,613623598153923201,491669974405238936,74884258279244876,593591901070101036,234855177248946456,185058745353553246,327583665970264352,445300205162986638,463926790946604177,1134928162488948239,148083420081497741,22619166679826058,308615419012055841,219486201231185882,720681941518042910,95286334420751588,908628910428558859,69836719614067498,435352373131477083,601257065698485361,348900344374920683,77714991463290624,743843965837567173,293121744228336832,790815991034264376,226877138529214848,78551246858378508,650137270381481272,577409268587715287,194269999791452170,423107977013523082,311175077815424210,26055824687614030,1114438701634695323,316805133416186400,156038773129898719,106646019416605889,94160169390913005,1049667675202826258],#[415445608394408084,1027376724639552285,194328796940453513,105908596113934418,649049416281408086,288723773587755659,875124052351626261,495429750082771054,726158380707661400,240555571718402202,208373195461439576,671892921250221720,943786253751642060,723606365253581832,26307586410678865,187085716206544144,1104098800157856904,408427274061376012,878248107129249293,959833778525660676,918926007455494174,182103956948595446,1085055336580875505,837154993415668986,182193738960298433,346826982612277393,1012486590892609638,88002441318740088,301605432924173079,942331398438863727,86218505650799600,542405591434565336,564048275747596300,1063087937524893194,781462384831603343,430797109872947530,737492070214404311,194994823171176386,248550243303814226,325307492022683216,486822435386656704,788209330573909101,587399853623575218,14163278576682651,514550744573822691,640957909647328468,1029709886159127745,763374769671783949],#[17805089741282361,434109389078392875,224143283938148373,576788846315204216,385909711306018972,367847164373235345,522804835870414190,3503692147174421,184246934411772440,896889949344301321,59567993060171307,399824386533914072,298082214026952204,494713342717215943,1065192185043068066,238538665531334692,7641274199574403,238496772388296795,610564193368001925,212369313764215501,1033584974871237768,761166768226182256,326039490535457112,732474547221835223,767732996258248736,417714541375308353,390412076511432292,1069400523537093774,644519289887621385,324578702524252191,445506169657187353,668890796154839746,673647631178902849,754407176984225924,219065443823407198,304456228058670647,227920604758141447,812883391017651469,693701475209453858,954485437186618817,462465956413289546,1033365868796700614,579937502783683432,558544914882062123,357424914909217616,36112377105616618,272604162132415519,441732490655011342],#[691344762536248834,635414377893496870,33382376551531613,439840116609960781,918322012244352514,395327961366044949,552485036927842497,1142108377205598178,477823866083195968,168087550367203579,911549156187762119,995372498231924138,571174751406701761,514259346257652888,490295061259846758,761533580689672708,324935377597870625,2996053226042409,199817846514567507,717559239257832287,399170316915896844,164093198277071501,153372942909619073,32318703170284878,220146355382326926,261081327786824616,520828354996944799,829755590685927013,490496898830976965,743186242880671753,435307305844622207,1016310522742539689,159424460245834737,940514448414960415,1124495756476340889,1071605069303547842,148279108957711618,432826279334375979,1019330919221562908,253363423185153738,973439705788139096,795026284639464591,490612946195092924,54093914824475025,145302815444431898,37490196057148021,116918449218474032,102791320239746015],#[606258720007370464,150315663135426056,342435338960453130,9362904977849411,15103691707166988,173726738770968611,286888019157516638,194368519650654913,345187839091410895,1012287396335236263,325641969833181262,293302974475285703,29661252318942602,268022732898251411,640292328642272944,468876024286430755,481961458296294161,436472669009707045,23709972282680812,38854289221109347,698910146569555146,401070320380454033,491379095032215373,866567057717002760,327638104296227702,158990619781128475,180505908518062736,639872437604967966,380598645068544040,635064199411339378,52533442633707591,267287076359435908,1020628962581940784,586355287395701395,960496168843387399,883168068100614337,94864062424662048,722694096124379804,559586089557636143,319120540120652653,54865713223183209,974009613480605916,597571398134847728,114895447020045826,774927230104680119,134730573758460099,227683936306774360,236029157398046968],#[627764432520631690,869248017090985208,979427626626143910,486757197268988008,315491280817031446,1021346730916512472,230247371913446283,378150848626454290,542740283833924640,455729204652716680,901944644584214066,435339578843191770,425965944845372850,825646430004502865,322113281509163201,556830713240603662,656571530526712708,196123494288371065,568840113139827088,951500263555784934,621119438187123482,888452546738458305,620335990746687689,181729080969581086,467075390379671109,391335666800401462,170235191901473334,962833806255725842,570967596676228746,34661543878440972,891449259910669697,1048144324746651168,307430804152245180,315552434797732679,315617669350715194,666863462095488011,313049351504850624,422662680894161221,779498985450155335,434905271979778680,308356536612078085,117066140774325577,211433039851624405,57405553744891584,98847885036654694,3767021382500792,313730289747739294,736432551927466189],#[954146047572063952,549175464891034966,90427773707253914,317239206579905932,329946016541844571,311830493277497893,868548284264876409,9512994065488682,825361675562592018,1074616106874408594,901237520800303040,498133277173231662,422240680034263054,674029155486057989,216251638319989186,655858829727636699,932300054930936057,72505038236095564,54570825080487321,73622860867404742,11831765763850298,654682347248432202,371630704274151699,839983848445624052,739037393658565059,327755103852041616,32979349503780246,224358715227152592,60882285831234848,283552138593939605,158477434181489856,166242389586114511,723514479723976788,415862989007168150,890347073036661416,113513128173785129,682859395625189209,302482803174189249,529234324152711104,328763342124039289,392612766903271992,969393099862933707,562189192178446715,387315301236573192,446948966687759983,710210294679544065,486791481895753028,15557113936354766],#[728345032253590066,194256798561482547,1008604246689086098,1110988934983954034,796337672063739404,466132488772659239,26396538636960091,870923249293986490,90686541070134937,887216198561958917,619292884142461633,293319708395622480,478067208220843065,268035801362527684,262384466738479539,1123191682768218288,568997705484885911,615415931966931537,760551237792556549,486646071445693400,378667420041420579,6646277058114982,994887625578204483,1055356139711171210,193705579508064350,741992617584186294,186911700654657796,323005388358704345,311832358083812862,906957512403089145,512390836899629325,917258539267302414,475143146359738822,199367673635481351,389146474459972201,1028105295483965546,37192873349200179,516643737376405077,381089809296834122,994805499693463433,612927637961060422,180517880064505857,825544223735467250,378724859452143458,1024410972157311384,365536879234798738,403552783780492170,465330571000524921],#[324683180951258818,153210434200243621,184381797136686841,682340083313391007,257307113145875705,653904709398968262,634420341239742503,559041387322990773,191975732166052706,110803310563305193,307726974735515022,509399891140040714,633350294477903321,1078792088712839952,345679497733716377,798523001139561665,666641059953643563,755255342622474719,69868289538513566,4920377914921602,195984110453522727,325641849699416387,1088169175913900642,297168065108396289,651355095398706129,892561095017285356,475179180863775874,741418453555067404,181309581733233195,1043366512421538453,988345625217073235,199650172242962881,43881044156281025,345681390852539616,1062869524201935969,433860992658587773,1045983129147415526,705598420084130376,373901159799380289,222984396416562833,757080353724723843,907597577506265473,1970889803776987,297075719310941424,199646834778200985,1038689890718976786,590027684571975873,437174175848490503],#[291783050826954333,33638465779419561,873550412263778745,145961895002722873,595888242346292114,919831518999638776,583225688444867987,1060698731525973086,121735385244256793,894964740527490972,250979511188896210,591740175282471630,1016319267693807768,1099323243813318918,876014044187428899,252486071341384446,739228167449614884,278219888596091465,60342165882661656,327004021505436245,919127204417913989,436317551162345503,73013315358521233,584532895334358336,153169942724782403,1066869946122366808,59446889856193,599589872931837452,323253744133901232,290553797314616487,255659413439743625,666368919555857760,782843952004984961,95289624067644457,493146936975390670,54346144341861474,435687173999117840,298409396181108699,166501941078266794,530676259393642968,961806481920101017,386047030367675265,435925378813997080,325393539117421644,1011780226518687156,293591697694922264,875211499361248973,1122491810964075194],#[702990439188473795,3391671045882543,275139171203459214,307847319733192971,268784283563791441,1014160113831121176,687051837813457420,150926975682662481,1063178631378803296,328285733755415061,253191693687298060,693705113473424856,68468855472859350,885408087004147904,684973799658653192,147246965736847618,414650841069115587,397150142178756792,170822331288160425,503939410114916626,977640253903630346,762109136275153643,894531699582542949,11025012367390681,302437310568810246,186339247601690970,698445344707841746,381414298395749561,151315925034837577,888720369940344857,558635593918128226,1018105447637372299,105236913696617627,709930701180552839,520766075398856381,1067917221832582342,2269485220399873,432546852020437146,321028211352031476,220857903636023098,513442410066546625,301785692672563281,977696839830869507,146563946837115591,416929578915524496,324814357995898656,84485426213703322,515231944204930207],#[1012025770351256822,976537024895214929,934995209181732381,514419418890562828,219169327315421007,250301628950651192,300622265753656713,264312130958981638,630928877707833604,1042432293096001390,27118363440910445,307529492680641716,94372218382783146,566359398499549322,942104194537382648,112746958721021517,1079059749470711814,285843900057595940,595787908188476299,210578902308286960,888975538214544287,333908104990482977,1014445256606189507,786249015892881498,438165545642435456,568144152943470053,121178042325283721,984414809001625107,462017514724319936,527224461516518724,765976845691526380,271432193955459405,12114013786350295,131660924208571611,422010406635247896,210019354693192897,6485816170813571,1065421499654671554,533461251835658386,280253985018611893,268012594312724498,425876263862556178,921408665226654732,363672232823305369,51368229083154534,417612913102297250,166678403650362964,70868768856730536],#[673626538909901855,345616426734625493,583280992778896756,22672842639290584,421222917525781184,1015321376590570153,5462792331119787,913746969440559872,1063490084264988684,162571448397936156,775801616714248294,408144226868270524,1009700360497503209,633120823645164906,590033514861209104,484384945297096192,224220326634649505,54102364709889123,564633902798137235,313084919656453673,251146928975628074,444230469576861898,872299091970560064,1082345033293972144,1074138421742410572,73774036322906177,391753247320226006,8102307952630353,502563133370543957,271045450744516188,601285478487736606,214106140153152262,201235370015463713,914416812950525324,703132950124194305,936632344612462990,255273725451661442,669373636063307723,774801384345874442,561759853082964099,1011190883286587668,158963731068117243,566112393186640004,802734700518148289,240134672506894218,646790743969209396,361047303850155300,3831526522586205],#[881241097403643347,358731263055039626,1088412653123852000,295428281675981073,331440110535847426,311886086100504741,318564941318299095,367799336797883418,120326279898979729,349486903084885073,577688549237614095,599025994067641244,326987791805257988,2182684650545647,41518443375428739,399758635791749838,435427774861324481,565224794805072803,765926622382952465,435452424523181404,585023790317082975,910933415977467792,593919965942622867,132910746233614928,414683785676555783,200701004625100334,561281532264454235,848996644426617356,292641709402758018,378152077382231185,45886837142341314,1013873451776271881,147627929152888227,32859113137111496,566012794179754538,72668981579354513,633679449485346023,585923652084628120,871732697162142790,349130562216823621,480116750214025552,588068848027173024,236411561859380834,2257996139635026,1004665276686062090,1139294322318431318,297413086586056505,562562972797112322],#[50196143988802111,253274174827530040,302401435667099338,441628937617779812,292219074578535876,184245377160265304,434183493601537832,783328458091858423,333772279781524040,1060422194518602817,543531384158676212,979177590988095591,790472116851257139,28514200550907129,1028080213598193428,482323734880326842,940456872767490708,7132989374263032,220979833962829312,630527520265240965,342610289962261833,1013648914578479110,98139907224032403,537696178452621471,481940087886890158,270669811552515461,486507607427133517,433937121102101293,1070991330253571309,797751530948300786,627415846081908375,924331339736052472,456981207811204618,188274958170694689,33305471663309683,1018694637497607546,939505202896554427,181688707667170567,70639405705227277,275332969944700359,335881492381144458,532774598203687195,25606771415419853,88741447265144795,314813062802870494,758918715975150208,348231320277676873,646791770698425368],#[411186745672069716,11894448290441943,937673019961934931,1024676747363334407,142451098727568065,149610061335136197,724122763137034148,541045003140591819,865567527903270540,218391652113851938,744519561970232984,1105846756106942194,1141105648899694853,1078699069029268241,92088150437927366,1012703689366594322,57492246215671250,690883010130579154,36341243408487616,331036781567096143,147093285686262538,27600736101957767,10854727770771022,161263205552529883,204738519526064728,833222253522718761,564237836891584800,896654141950377512,128753629419401790,727837223915620765,17416707931150924,206709068640897668,355846260286685760,58013652525383795,473407944841331600,374407555569721681,870959308970881717,8238692558711953,353638539468153880,181467395839643148,801408060765398436,774853195039551243,267302430064833]]
def G8bank := ptrBank G9bank G8P 21 9 2591
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8O := pageWord #[#[3378455752224768,6756636676919310,11824698405015580,16328985445326893,19707784895647802,23649465647026249,27028127641608279,31251283352903778,34066651779911793,38852894866796667,42794369342292106,43920681733816472,46454643853226142,49833237128331432,52930080532025524,56590217520083134,59687060890235082,61939616802762965,66444109967917276,69259478428479726,73201090359697656,76579614965666053,78550627148448020,83055120330387742,87559957193605416,89812444420231482,94316937551827265,96287881065472337,98821843168104791,103326405136642402,106704929725825393,108957348132286845,112898891427922316,116840434572542353,120219096634241441,121908358928843180,124723796041748914,126976008306549181,131198957809082822,134577688573477333,140490106478678495,143024206120976884,145276349666296317,149499367804391941,153159573612626453,158227429115195940,161605953754718772,164702659669140032],#[167518440446542411,169207565285413461,172867770992931418,178498507712688747,181314082365231740,185255556874281605,189197031400112788,191731199778644643,197080324065927853,201585023523758784,205526635505324751,209468453678883550,212283890808566506,214536034320339700,218196308780913404,222137714536919816,224953289122349846,230302344757277473,234244162947609397,237904231216202560,241564162012283727,244942961496159069,248321279826228071,251136717006263154,257049203647734658,260709409422410647,264369340201714594,268029477189780398,270563508129350586,273941826476204995,279572769438270419,283514450172867556,286329887352910838,289989818115425276,294213111248905226,298154654544540695,302377741502817318,306037878474114102,308290228194645056,312231908878890057,315047139833377878,317862714452354146,320678082845795438,324901101067801718,329124462937547906,331095337681372306,335881443245401241,339823123980014762],#[342638492457354425,343764804781749442,346580241861084357,352210841175413971,355026347074938084,358686552799257840,361783602394948860,365725145623471367,370229776294724888,373608369620145444,377549981551383859,380083943771485502,384588574342034762,389656086264001879,393316223302423916,396976497729447286,399228916219794821,402044215876969869,408237902617224599,411616839607190957,415839926498338233,419499994800489926,423160063035540949,425412412789630433,427946306239907306,430761812005168625,434703217878640126,437800404879726091,442304829342184979,447935841090852393,449906784554161720,451877521842243136,455537452587984456,461450007999260247,466517657410537067,472429937876801151,476653368482797199,479187330686129822,482565649032971943,485662767364929204,488759610751854270,491012029191861963,493827672479975122,497205990860388061,500866196601485032,503681496241895155,506215458394859262,510157070376417031],#[513816726261040917,517195594481166116,519447944184919853,524797480856176443,527612849299957577,531554255123097430,535214392077600609,538311304217560943,541971372486154107,546194596916934537,549291646479079318,552951577275152290,557737889115097006,562242657225279422,565058163124795341,567873394096056280,572378093469992931,576601317900777460,579698298743437312,583640048163952653,589270578775586844,593494078151419953,597154146420009024,600251058543183948,602503545702680662,605037370383136862,609260388638701672,612357438217615478,614891262881310848,617706837483513996,620803680870430868,624182342881794210,627279323758008492,631502479385417912,636288516313888965,639385634612287702,644734690213640416,648958120853207284,652336439216855299,655996644941175056,658249132117448988,661064569213569316,665006043739396398,668103162121697602,672044842822723914,674860279935633751,678801685674854750,682743503881967983],#[686966522137545083,688937259408861577,692597327660669330,697101958331902367,700762164089797042,702733038800067001,707519006908373444,711179350138771922,713994443671083487,718499417939708394,723004186133805564,728072041686710799,729479691565648411]]
def G8seek := bucketStart G8O 1024 12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C0 : Array (List Nat) := #[[503977406287697071,210762662141325147,634596528279561007,331006239130861211,50086951999738],[524118234954811793,387105108105159886,40019517901867958,373148204],[949583969180212492,1085594520364925562,194783923049608296,189620329048734293,124895095952578486,1277635099851],[441157262916114171,799588824643742635,805274637156746773,664365466889021],[393301937773073862,182359901896456019,802301268604790818,393282932223237097,9240879],[341753582011057400,919964969771683898,509695000132128573,669189788061699197,1016722732476533522,3],[425723136397908251,948957540807485733,612698158940908946,824241421802594766,18772846],[405669332260895185,214775702729761777,152618869227730837,609256268036088648,18199938],[985710241685870270,1073844588653253172,220589928824624826,499198043192101403,56112068111],[357290235848564193,811012485884121430,635881281064061230,606401156184275791,73],[220713333831942680,570536870649279734,133774172787655653,1053120040309303957,773484131157507330,3],[243545571776630452,997056790982088119,570897345435770276,3600505253118550],[391285345024547113,283830753333784909,361809522555393966,304222222261888345,629775555707497077,41007186],[639595172487559407,372276492280831583,334721734240088097,974259883353463807,28452877179824739],[429563327490504623,168580758348793489,731414522751169389,767423736962866594,16095647],[809511599611812591,805297914465449758,826226162519829951,713807456920584022,567992618471],[574641905990118204,214216293429298942,954641262978202059,260643235949357825,159888380272973386],[179319914982669469,532927309729281304,830250050713412967,737056276427579629,54480766103654370,55924826],[158197414359733858,1136670801514685312,33057511837569193,868898873320643169,147685366],[1056993439260298658,46138506617658018,280812767082286495,1731],[1042095705729039851,837817373507440451,661605776013666660,196088862038571435,1122075589964788],[894735862343554233,1044037589423388090,867494086829131827,479928875240592607,27542695407],[623026896469850772,743406075263187448,692678166054783826,603254672753976858,540738944],[68345619831273836,703497151339823415,167350336142967655,273684947137382360,505825179371225970,429]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C1 : Array (List Nat) := #[[347291502415055317,1145941109419440230,1016069240846038307,1056602660942198244,1469106628437782],[24681186052168485,177416225779558512,70870956471223206,603847513163605962,209],[90046090788485603,1098777670008696620,379376535505147318,706358448645989931,124695650957770594,6675],[317556675561053026,437909068910002598,64390827757402045,235588854932140284,810060517122319967,96723],[99621012655661881,366153793488890123,956292618929159255,791710622151582303,1084699388137930341,158360813750],[1020131912039395054,172278094030989703,591514000567338737,389139471437795752,399712930423046902,6760615204],[964999634399834346,353866115263097961,459888685909333191,63057380852901691,125562794098],[192708080419210763,928771589151315964,465261138401817331,755852660662769989,564920857808518815,5],[964704530180620541,1036708613508834980,244320967599529226,555969853469969995,278348984977827282,115],[1149286495518039011,868687873591997779,727627439294459610,44159101644],[457907943991683999,905452820368405290,685800928347808773,549771065850568],[833433833058084762,165177795741411487,767576248657278396,72172773224560069],[754699136786786380,255450821962035684,877469249400879026,6772230038],[319069374718502941,569445359192984971,113575035980745122,314637135624034818,101743071],[37055152690543288,16969718722453124,20028119904649150,14761837619254781],[373638645450644687,424452250771673890,895509343033557550,465172326085708804,2],[147091319013375467,258511614653801073,247853593567113180,117554955606674250],[839866845466207834,758191897168237192,1084126921535485126,564684108609744450,502370426331463300],[778502048165961049,493494706564869588,730884588088616592,600428851896571784,74102839220821806,2507679303175],[99466460940070015,208678473698718002,753491958053540668,359620120351164107],[497588867795278893,564001564564178858,1098171580901458100,26823261950255],[205850251958925486,796156019434873477,30801953025359636,3047815727219],[270097711408248782,589609944064924899,1123179947930406918,941385870247670710,10846825],[620715823302654330,690287778430458324,460384614971092057,381655942605488738,796949425071242039,392054899073666]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C2 : Array (List Nat) := #[[811427660380141454,1039486317126735992,610945591295391330,96864755498370162,59],[15956874538912181,541117514510654337,382163593980727967,563759241952660255,1133559101325526361,241669789643],[364700615226165629,912815970406105287,310390894370856613,5931376909153580],[759136585535800869,518968372742302884,304423755771845811,590534125],[36301367651527504,575406201441539758,1068471185729159381,7376395393870315],[140038339836755140,366171570764809401,832392706608120143,846950074448155416,10168675632],[186707645869464235,971726941164572007,847058473454108394,415183171786929139,1813],[331445809747664448,377099470844102283,646576484982856519,42237838510347608,20502977544],[157093631144609741,1115873861915627306,526975274714720461,1034279435938060666,4280970935],[946253869394762246,495057299106981961,287230331411202728,575889139926313950],[585858329466026931,393056949185801336,606021562265825156,1425229717],[544313607024431906,73030146686092820,687700773344482863,1009395340170217811,11777729180517273],[1049832642280952417,80567221509312888,922083347787952666,323576992620423663,5364558311115],[746029403913311878,535722016908185969,662972175789870445,538338422712958072,519874143001],[88009106887975570,893125183281453649,931435994336742468,847751172667136399,6697792448457306],[922463446167655045,977505272286003224,624463744466848435,337519231466106485,428200],[52712441537707637,622357615890792593,1134413944277867911,1050779073904392632,702481018434043635,21974639],[816128368725650497,301290244299049291,874911036963928110,374397179689461202,5860237377706],[107047821467186809,867314947108263170,390376750576532198,577174549694785712,3037],[1116967364225951288,768702148603655872,42671772683649793,207111034309478866,1412012],[453661553255555945,457255480068245238,1129834297502487285,510588470714415261,10131595954827],[528571063670951024,113471146354268119,1111246652220268817,79494057014822],[288102174164390098,271197201129582792,880144134977351688,496305002611083436,63611],[1148152135765834023,998656528278762048,148911070233086427,83022634631]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C3 : Array (List Nat) := #[[936110044169527384,298203856304496635,626307423267737111,48149442696497976],[729870455525187159,570442106019359576,61143610770361076,1062075467718285559,880767798],[1095588693620756075,1073837906688731514,467006946561182033,133454290883793],[729811460505664444,921993622394855462,1018354960173073917,735520764009820268,1944063435974],[803847615074438962,1083501263310164768,812038220283219466,502155782904756548,28071061],[699697353282133173,799940447181880286,913578213051852351,1100966581290477930,119242040126293117,26982472],[768656704053914391,750530099046126283,858810165664873749,392141916827826495,413874253576956457,2554],[396051940503727230,966817587052358955,465504020499807201,791795691015064953,174823322904532],[698652653819580037,631858461632313650,736414456618113051,372297278813],[458010294745880402,1077663171171394224,969190700446635416,78507648940329174,1304292],[604316010594803913,590016785689510820,512289387029495304,1114365006800857569,39487],[116573275138292269,742623241840832716,322665654588122956,334162403664453191,194621103878645],[1019590115757533776,722028177026222558,455265549385099538,545130770433450715,1032065954638369519,157886207232257],[1086251760534885700,755097303605300534,500831333701327961,992473627729164538,738001427331810773,877797890305868746,10673],[502645233359188835,620241952685641179,680350050220954703,780016372679438831,924156298164781580,280],[277639282291034358,775007003528202101,806350830542078477,372804992946141206,410740438464235071,307176],[989082034107135274,762587974685889672,96605402595776939,761355124928165500,582860],[1023121059893388562,1022079489360470489,67812483255004299,364077011005606138,370532479782413539,28],[887341471437595075,220815447938434232,1106393521146807833,861726105678861749,9458880261785],[196684347063857768,336968064643763000,498190053569058025,1013881578723884944,406510254027809864,5],[680846554466356200,88344352528530689,143940275522126477,726234329847139729,926995860058617615,2],[241264649968668841,45288330483820598,936835683467668991,915947787541963040,447340424791643746,114111446],[337823227627894049,78746175791776094,630780621548879077,303857095647614784,55942092],[257601199164577081,604288483445901664,524408119632886833,940100695891605265,2893565]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C4 : Array (List Nat) := #[[79458087787109659,304695910510992357,507134956086479879,1137489641211548239,106],[123182224869091678,166597171307911429,171865267145807487,641807553169818441,486384101],[1119326515747650629,742610169355832583,953789257467433949,1058871973023482955,340399233552768268,1012],[333058827474346561,877491419776445898,577837500688537125,736106746173849753,4452611629909968],[433985710429620010,553574169068356673,1026023754776437905,9019493644315],[939425418944498849,976941860888633916,1089512120835627673,922385263557811883],[733384823117703624,455660107108107358,472262947232808029,689390382691280223,51287168],[48166860361738941,274697264056520344,812408257110909358,995404759302097615,1118605421074731337,51],[693620292290506563,680225799599677182,399215466338437330,40970408327],[597617701596208664,147393333721678782,591932648943211360,860958055530368805,180526451126951498,412],[179558845485733479,625711563400183690,851512637947813589,757878670464503127,13078013033],[719172896692503597,821581755747532764,213026143013699682,124525689875542042,278568430],[815590281945006282,823900321643903870,740540338509470044,621401302695114],[718423448199689058,795051852713612847,692475345024966567,548288275252731041,1612050620],[647699044989920014,125402784804920072,839574730024239041,162045388813357572,857291498860172023,960098381006400889],[1034298160621010665,704489825685535083,550630538705054740,287926221086678293,36775],[465335855168853164,839598191174780137,582919263594361350,597254899567048451,205367174934814973,9249975026],[925522854542053967,276390062482503695,247968347777258459,48003434565419278,4683327609918672],[806350524303146130,387516824636321067,102772486654918261,146217669280209695,1043552227138530694,4],[81307436737071391,997601274296356812,622317744329534904,786418233213403488,75118945],[1013529319319820797,922085938158386691,859970602078808312,150482076229146699,44],[277382809665798702,280320977775837718,1069391715635497818,439107825265439172,877951158720832298,136717],[484283288972431604,787084277215834141,974312591694995697,956235377307558113,10305423338659693],[1006445786402063545,949768995354529201,473393928668599414,455589158768978588,45483098375591]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C5 : Array (List Nat) := #[[712117914987586155,202944382224828201,235653511682828032,864758236970868849],[534485331981912984,644857571820029150,141074654526253901,62818277698856203],[437202551858306757,687651837690990233,20551235709362357,432051916989559088,112319245100555793,172308],[633895007072811481,459917191252414213,45672389766714024,1119458674881267011,188401995354942],[365935128308382753,888686758551609137,413387129561305502,980702390500740521,793768371629984002,23909321],[184909809750745254,1034859131538202887,1065864566197019583,38925242483673476,36747759722276436],[176568517376625824,994932885503122311,791338078480387676,4416164],[21417152605881258,677830796982558001,605367332166316058,395534638493267243,666283027],[74649235103980328,571921666220797480,846875302534981439,142557206393886539],[1043064501552353201,793736984929764010,207934129466392189,1135565595332347498,953437965],[668016450500301534,497511782695936385,85513756467075239,668074695542846068,688768698852455832,64953],[234824363395533300,1057559510883626457,795853922007560339,111751891036095451,1017675896576492457,119],[550010390879006493,997141761851302282,32423166025487741,674402462722223069,12],[311934898106738962,583180225053742484,575628793676942480,127212134403072422,425705903368753255,175],[933837361655108394,448712716726701852,466089859687884354,1034177035947708401,956429571656817530,16722410880709],[191281902647911441,550156608630213467,225277965521668594,195078527518],[508396884214700325,190317239354141035,367714946736246648,250488366176391827],[1094068282459450279,71980541872255277,675014278265679799,1131662917152861465,154011810097620926],[875616524410113965,126559139810432644,755785697708346733,329661451913793376,278538274085139272,2265690394790],[992962698305772804,1104848668094078586,885889522805571232,1026861921321828816,16668510987961332],[666931702908776638,305588489003160172,966290016834470837,483043159501791249,1092],[862058238947160969,731847155707950514,828729338079272706,784700457221511065,1067535227223627492,13777061],[308838385739541963,234007755022205089,544243028739000236,309226519957839440,147068289004],[786572030299536498,419986048873837306,574500548662267869,703181495282155581,45684081353]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C6 : Array (List Nat) := #[[696668406879501241,23925908236882958,726884023736276388,424525623235895228,13180908360896440],[85529730664578202,265787199692710747,637032060788891952,1119440809179983234,55119962910623151],[855905472774808832,600787903955601655,166662353449637901,761554614365417410,4974837315753459],[366107113351018938,993902132252522359,521454308718771756,924946123320913023,137375214532603656,241676825],[220491654375006260,786229409379233049,76469394903654714,624752453017161612,1103869724319780054,232],[254217260825352647,588923389895735671,237027166574541636,263095547147582046,173424429211668],[244174815401942188,620207360064253636,335350083156320326,82329589341],[602203075611139304,682525264573183232,876880995868800118,504981310708961387,642712624],[997154626136865382,1048481194266764051,350169564220588898,859884149947279753,166252322999290198,486921314601],[896032671165066252,672580852306911714,840310128940117559,677611246939119679,6],[1049481986807992556,902951324001804061,116546155832875134,15465995134],[909775014088337872,516614981401262729,98072628844445729,42005563335716134,514398629460231951,38965108624],[798014930277250966,1145930987940877506,168852877434622185,120749872153354133,16662525747],[29144710227371703,428747090681377457,690968280445841164,2216973246207504],[1083924100727782881,977972087132204148,571351979770848660,182996034915816884,5935],[672324240953495396,873551390200435994,526350376790932930,370652562840301396,161663218],[501875843637902911,827036912678436026,812389539952146096,37035425178436637,1340664552926],[334349707468135899,1016231224483203853,681653972022568822,532792834333720770,974830812592937013,4320235402344],[789036282818755572,252451308548855444,309175287531593294,954848494015378895,1],[858095289392277867,89183168132045943,581498152489401545,276644356774557458,31],[308127655504864767,461924914076504561,1091767560029860611,798088088928447205,42275783070078],[418155734390690464,584838498245873457,508547430981271461,424373112071953803,10777],[931250187798124264,1074174001255920572,441673624898796711,823020704231853023,751025521824941958,239314],[147595697243004579,269744826395545608,466134299999078149,304816729879040986,636961127088894558,1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C7 : Array (List Nat) := #[[544808535007291382,844157421225484004,97771256203526212,852733107421906290,217771366812528941],[683879498279116304,1079747818699170815,37734443645681675,468970739084818585,30110],[761813190932468025,871404035484766752,428790562484716867,172535317436936218,587541],[657076075628573144,669876939513607496,427209359670340555,988287478936212483,52022435599],[306362039709435757,720256789342703009,280234184155758644,259173784445450788,513447900256869616,2576],[459195176234926054,353413062452238171,476233778795094062,37685420030172339,5079531597281526],[441551470402786108,465014390441617922,324279639051959030,227965357942884278,1],[641941719879299688,133093324173367709,76857187136767425,191612458514862819,114999960048300180,30608928529],[1152773764513229264,880242003341406512,129754113723974287,899002962973395101,28544598],[525154380417202902,774457878623163126,836582967150645421,1056687528384364466,894670107],[968238556852508729,173275505763199213,314695246729439313,146867108087562256,866460326128684351,2],[780422202824346381,601032298673836241,903263983745623792,671722013673343645,68823065525798707],[154181725037149684,38855867076222834,233527011168854015,923140445462822038,107346387397],[911507353384555034,898459444049559003,902209089857801721,597511361417161133,888180104203657],[862205240385540522,232897718993249441,421972398999025617,113723704459359432,313864357190448205,387222887648736310,1700924028367],[671577217889270542,371244387505103969,528883734635502008,1020728384244435032,673970204268944643,5],[89490797003142497,457254786770867728,767758068204121465,246096405696315248,347300509754199008,3880211],[728169541256070068,245929024955069717,509673555817302985,849963684312],[354720470790338873,299662453258107891,76789030654909774,707601963795224226,942917318481805643,276592],[774666961969477428,582148775453275602,127202938259959967,416869835524],[954188025007144172,226846534949736482,138512828952279975,471683578284946065,445496705796904669,34584969863],[862765409631417199,380098658075665010,624512517439566952,86473271027746147],[473689558463445944,1141410366591979917,356225501112576889,706986604397],[699868732341770931,252402309383056877,621402071067950308,822336470350838974,486374492155]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C8 : Array (List Nat) := #[[446461384517666466,901444398724748490,567094447607377886,463239683677323548,43303184841],[500890501252560962,228504881686913110,503193803153307221,32518652577659292],[968226359604827011,1136711494205476177,946320952853741486,630741109721958127,112679533262162905,613813994287689556,9],[922669476168411323,1050414557404504792,104237121473056932,96493167],[565854931305719778,1079354588802856022,747484713996581504,457568964355544771,561212395220],[649793353406104351,963602453710926978,1056758607258140048,386726481007285653,175231426639459068,255],[1112893145511303915,13896919126891314,139322015618183950,46439217475731812,8336952044328],[1126599302050068858,747777469559179678,671426074627478866,1087803372648283014,48349],[908071964818380174,212395261497167105,791721612913786393,604975605181751771,12481576558017441],[637502217956026902,901337495965604607,642994512490918446,810914742173235795,600747157882137856,536855],[257478072042141726,948084512049946076,1065014265999024304,11109045028742],[782381996909230988,280343682156435672,1053620280980487940,242542362716546462,337417853904010],[773488438887832393,1092866653795888490,638404720632141495,95096503732556201,775140536339870872,224605993043435491,8],[14397851197519323,407764820657309857,542071582526053246,86008201526732742],[219086831290647633,635650211302674821,48687724110213099,890397372295887359,855727793353452290,3175],[478058468556577969,756903997013862210,386710742555869492,101567144334916153,37267221357430],[31016874479814427,580591411708867329,1142273355968319122,17411358947763],[18351366391128373,162626279518220744,917197238081146087,633571422281403376,4498254285519610],[503334650872886343,684196785616491961,316348763123341506,212727163151955531,77892194504728665,794562100813679816,617536947267839810,2113],[762389276782903784,457849060116124818,868046875695400469,428491605331025904,2728337],[266849254751378127,1091424258387642514,496361233851524431,935586178240998113,1007068070015727442,20],[903620041397621562,607463509212234445,228592302805910941,411125238896065631,760325694097921223,57354805767],[121412513691908700,473427410386887697,394754887965084595,788799313907714926,734808885825218999,262392],[24940310011451086,26814573515567872,540380097737052931,57225234437977229,110802]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C9 : Array (List Nat) := #[[747372612685530205,1069560549564671552,839520502101196656,775231841175456346],[236781765700151895,152195304026008218,70506373705860388,722729792065138418,2421482950663],[769985040209900053,244041940997241475,535598068816027486,400377805089568557,16155368179847576,467610],[372614364031538103,471096258363755050,301820256779076480,262511682984044025,271108],[485936863263661694,868245919017477805,714223006456203880,381874879],[791319717852041972,704769800476000809,991550191856939157,47620532799985625,39944908649493],[289189758406758518,840910300748115597,774351606317398982,844362197839590224,220040682],[890092134181007593,736469293215281877,1078861648038797442,464446052832719161,144024280293363393],[74207730560248131,1078303865146752184,1143128771863740237,321593830],[174766105787836082,952902490159642388,884265392636864254,159644819054445973,93768279028905],[874242236197273008,404855997211349047,698708837758652575,97856145396404959,463884455],[109086922615435393,231120389872066895,983439083736620650,447310353722171790,897031537269175188,1342992607686],[635038870717544904,1107283788762943228,395579191187579724,895203883765228255,483750170758],[440553567701554494,1108912933329391806,1092999474290388456,494708302297036957,1130713294879622177,586674030841848747,11600],[25911559534439385,933021761276921594,132934214380016222,112401703680962346,1136747342208828967,62],[664676656860264903,361812217928233178,253842190815178509,740145373657999621,213512843780088379],[310357107171592308,518353733560020473,707193181568383123,909734823862261293,327],[1053758673801131154,412599087488045312,737314545790781683,661698644796810805,60623299776],[439997708298304646,187932884039200687,766588623133002540,42454713],[92757250161393371,974969793724402559,686690071911498295,790717363381051855,257269375079148],[314223811540966966,718533936919198703,865290297102586462,599349940666290737,228552620234332053,1256440],[790356148192551985,490415319932056774,770240787639965825,485021381576045533,14754314813068412],[662115879422703774,202830869126164874,321252634043863324,701451753231742597,165545318384705361,15803],[1143721476456065509,1012489458929792140,67043100728844567,224268343557231164,865374814751874200,33]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C10 : Array (List Nat) := #[[233861051942468516,24614779072113393,311812400725502900,297207458072112639,3123635],[217975854810078110,104432757518617255,750204857663656479,371261095562538175,3],[722223520455883135,330878209899202004,499146417747388617,136482250707983222,696587670571535431,71],[70275205693282312,111564915741310446,9766643695456316,5894761031],[664188458752844772,243737065160739127,986727735560687372,192924090794479320,2709493],[969717009697721706,1033766315771281649,1877826238058342,596431865246141982,266632523716412868],[1024124200126438743,899904673663233599,73216114533096656,148056773520210704,1128045088782928322,6107048],[738173174637247995,1064933696855904475,1094161949027433612,489278661395146705,124706342125],[1102963180679186609,1089994580925698370,684162988150866209,897664955223833726,58757175],[540392903938186568,64328109829947603,810542544970111179,982870877279212757,164136478624364699,4304889836614],[1049366816991515563,333394452607375017,951624711566086095,244737245256038716,5037002441076],[522285214486317037,443572349146423262,969872664493316072,14437104936027038,30344994917763],[597038031006513765,512038303519349455,71256987931213022,9992307224],[935641579799479741,821338328942636537,41406208438813077,399503763409776244,37],[190787803144323684,760530664644185083,146387959571002595,193971122739277732],[1125281583501986402,168574001541842477,588821400580309875,169613220757585040,100465237580642842,48234712],[779342154470603931,389283536133586044,697186338258425507,905385867681401111,439814426153086193,283299841824130647],[1012895255337611124,964774919184457760,1068133109833177595,660163009698316052,7013666643888],[570633122005916770,1152024598080563978,526307263305997164,87885384726694150,308283353930660020,2171],[570875044994119088,238569093847865386,588230914063220304,682106817397068883,29098984723004488],[1032775669237074249,394711200503009482,363035272551272996,322603024608224576,1964627],[1011885899302593596,66778481888578871,329748273127959071,138151803817017434,201758288073079],[418385360944020674,1055412001761164168,557592393500025906,803325677],[1114592096462033669,148651691383546980,178710355045593026,68977393256056046,945871]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C11 : Array (List Nat) := #[[875431940433109738,1134744845753082701,906116146009010987,276433720746276],[734495297832641228,836433926304136290,1070089967605146383,816623135201330735,331887980401630818,94234013],[520190270640168990,1051142107723544080,32130850609017864,790203821660768944,47451],[500592280939559586,96330639249520678,931393563730843612,1035425361537683390,709880764117261400,6812741863],[1016692509684767186,914331134065074171,698892728512449072,660644003402793424,413933748448808844,1839435],[582699290760567897,247745728160527193,1115163208284182118,73893316859405622,1828],[1057532438034828559,872381754516025373,273588703901625857,22601732195391],[273214808945505450,297932298829662722,778860971698243400,44722696230758923,27036405880025],[898672431218841311,314038291445613465,826290158268953068,889070653759170395,972676843939693579,101],[614393443383798544,305848470876083310,193516432200575752,773669730406938867,14635181519826405],[160873030286998967,824768473882626794,370746930794420468,870630680979338330,75],[201908393948336511,57255192568301591,91960987523007002,46039876893729],[656324736878937287,135592147201474303,841848823616394846,956509088888],[567451000989546674,362542876482319272,1035007594707043417,130222682645764549,38009339580350197,174806020851791927,11],[485238175243303542,1133636312063420854,458486446709536434,1005324657989161151,986125396624217203,708638795061378618,4471138404489],[612134805412596509,1048864708781355935,500025909691308849,97777394054455487,837008031175522654,6379],[904562636951034217,290375615535389295,84225009824230919,1060801861757329831,40443458],[542738752311026081,312199812428105305,319750273519814913,693389042025749626,9304814726417],[544849944669780383,836002822066407155,619031305832233866,99113962063643873,127345577365438019,1593604],[889095373097770031,691141486079468649,750504014347593126,81855632644026025,632347726763102637,203255614],[55983124818883825,868498619108287531,72451311098017174,23655181373830842,10785008610004593],[197981136445632382,1034170359966890613,448155383700567080,753363322935320574,695608],[210308488646640888,874574858317418945,95751253433083886,387570180973014483,8184812],[638770130563125590,480095475964726124,452498894019549111,561842262535269916,93227584419]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C12 : Array (List Nat) := #[[690771178321435157,919597303720398329,199553246070837769,419449284800360811,330200518854615130,15553],[346725182867601094,723051420162259959,811509257613915345,56002153695900053,10357134913],[24183347575598416,664729058023390049,72509820875252157,892944115360253095,442],[204021289896202870,840070475510254638,454915669909503510,615803239710838788,2709],[512418381290633470,19737808147794285,284864298334843904,563442850214425474,596725192755172392,12185364],[158090179177021026,549811204953210544,974701329333587522,18992791949447691,1012738013306936168,3238102],[514704741134204451,286809325357494029,328876616321016948,654812483153373941,21714],[220828886669130444,731879449522562518,396226346903266389,7693030790],[439376931762207896,84262066628245320,491992636345479486,194700534525258369,7471435],[789387100628023679,294989204449933065,597583368597473937,643194990871190378,6670501614],[374446268108569879,669629742374476563,594984410009364846,1151993729986892227,49463],[566827219157538996,682547304405255802,685725315330009782,869670375308790303,29700443447614459,35285039],[1109240671597881933,766858132663934762,575845131714766842,21551251215922670,3],[416579379354407993,1056714606228505804,388105096679730156,700985276634696531,2568],[684807846126957736,428557239648833901,808463582249523028,239081163908593333,100753538901],[865953483023160319,561935940172220517,889320391536538350,43355175461219144,1465545357],[529669793632810188,333006983098735514,957078577477412137,1008055696426572486,382],[966578320507157741,962723774081239591,968397554434309086,23952355049088,269177093],[524014354838183566,946762429901748653,862245786174783908,1100532215707978151,383086197],[916421235214815968,143337536988668851,172663775776337268,190881971781505124,2289139060],[518199785754664712,853089169559722921,1098303081065968362,150816652102918442,13859750439371],[697918509456061588,725105943764002389,758781592080481684,1055613678465734433,83742306541300892],[120416395350932627,1025592243165159494,714417602111280333,1008419891109927921,220670405349042],[705763209714736306,785210127367166294,1042012199775242708,3163867]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G8C13 : Array (List Nat) := #[[287097552062742202,98146185861045003,311165409775044723,36558836915733831,7452362208995],[172865999606015145,5832548810132562,981846121144265973,804523989214115159,318],[207609308992519821,58259569577029498,714774203726872031,735313871085645424,318878083459973109,3167641327588],[736564316526046163,1111569391770025337,291093590368488560,398674030279320300,317594943767864053,2055],[749940889669603251,578860048026843024,884295645771519015,192750479706257903,1],[1039892355462004830,548343686610564607,611430606883824232,542742287274830164,1132926748753959602,188849],[840441646974706954,507357326118811634,1071194494067152155,788372930627878354,13049588684325489],[356317071716050927,853369184465694060,746352749340939964,13682860556541939],[948991546726009615,837525757352676418,620075364237741368,105657636784311699,48489698056624724],[198200735309627728,679144147803585818,537967120024565050,19121772557498994,317203110],[383645659806229925,389439282340912265,789909109647191822,778783938078276415,17202085321793],[628033097208390591,716364653273319805,580099948942790274,1119087061844095946,9081127853663]]
def G8chunk := chunkAt #[G8C0,G8C1,G8C2,G8C3,G8C4,G8C5,G8C6,G8C7,G8C8,G8C9,G8C10,G8C11,G8C12,G8C13]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7P := pageWord #[#[166474916592432948,126144267643605353,200815403124399728,564234455850804584,191035908458692088,33506660622426000,253749743054808446,198528206679588496,637470665561677457,248270006001078417,441173071917056808,157388765365642053,681539073252579644,461548897668733452,558940475487205300,485474252386411688,519055342195665849,604599991441506496,49419273803762834,97499832403621824,525372604980348900,365051113728457408,5924517000523664,540362047796434216,728985090822219065,48343807271988369,691489035583078435,317716441753762492,546130038937064625,635289327680843900,181681756730136720,188791775690189737,675646048253121208,236782685078432192,323908553132182030,212806736670800500,691515291334765048,330662830545116560,514413457720774840,697426123037947785,31820365454320832,529951885621836944,359320405112291084,446388986769364672,708252898336813836,704744203766698314,91632593870840572,478631202242263745],#[137289842006878872,255456183849311824,190155488863312577,682587042609628048,459825740087794800,277142921365759632,614475741163207436,74028487434297004,225543155741972060,389539747896641116,613494041250066832,82120574964644180,452524148627940544,351493663221218449,124704801832424768,67085744929377528,343976200534185850,284365064156765251,90283477660357049,660910113434956042,359937678178871780,375202040930334610,134474674163234360,75031270925571252,390283752153278218,228942515411639440,440666750561373496,437615853358609592,14847963700975630,552144624190847684,532636810225989497,129232311267969168,377107431639005117,19071657205877840,544408231368398752,419129478418272395,68557420405878304,562548175576015608,145611750455364688,108155094620832395,527097187097232248,622781468791845305,61146648796398166,671811002328707265,350025692781793168,344438688962734520,398040877878288517,486758866537769452],#[103513005877156157,123840706791283299,701728543333549838,49360564786415184,492999176421316,686860883573443728,332628787936669853,328667308950398657,320486040577586720,424393930963396234,209127161540879552,564353441829772280,147119238652820771,365820908324373441,474182035016600864,679885586488822196,130615893566219128,419891795443375173,260250186180580545,172114358940704010,562545501585695625,591027138922570273,599317493008840184,125863616305388044,201980339412139306,691118449055082904,130199832198392232,474191312491857856,517639238970712292,429743660516628008,237297024914249360,419856866747931784,159306341214959596,433068033840637450,392868715043153144,601446654381915980,539114768013954044,341125921426178276,694487346615207160,474106357257563328,238620555312401932,442638503101309560,168313422174817372,126205667233441728,679692204497275148,553587161862550599,629133183796323372,546554159172778681],#[571042761835384512,30048015689732789,637693064122902721,91639447581828092,93099419612257216,402553248315278276,459861279391493822,387879330703137546,646449077261205228,37929132344371649,510806788493463305,626343729078400848,513903579338599660,296253763688506800,216947374243109384,332914616932248256,495554851527249576,33403620300947465,400980148273608640,383862068583354785,440785688492051977,481252345950338753,13159477610456513,708279212798568640,114032737660492256,414425915146596860,667588566452427018,10063172004470613,693027092086131140,361146114059232696,433203197876785600,475007103679958209,86571291331900841,425749800064207296,408974796580781836,616610583227548864,453104464064415377,230844718115006644,411855215848239352,514270736846993628,102729574711831136,251850228077510944,253644577750611724,280872732266526913,721070034600972993,487244761959348664,147088351817093512,439726155340833988],#[161726727662473302,605664268549145193,340224429714908160,400971388826308364,130254244971441832,144046087207092108,468567888073306104,513059770161472656,72352719948765120,728167081985539216,388354493165022097,46140546176353626,605703961741596340,241312159786678161,222824153164963632,539066365483864508,536225486259562232,32862818240286220,157838706801471352,343892457504848825,222778929760022282,668234940400271465,529051222112613009,717312725579585105,110272726057684585,97506449753817512,707076644645985472,586242565020706953,534733574869695936,335791136880984824,356902085973209281,197982902167118272,705869114753260553,638596984973979072,313951646392109649,420164475335020736,513560078608066900,258034626705012928,369286771642728376,508502250154524609,120066915111898198,61148843252821377,358973421562241616,176084931150187677,112319738122208032,155290768050750986,175126111385599168,264311780255797184],#[405596684203576465,713165416894469298,708963395105813024,154239749581107464,410989246990699200,141819951849025212,457520510400948608,534604565753227786,282190152928878252,110632972394526144,577878605981508016,142980594736138818,583146459348963449,352002174744587176,198488636633656692,459781202678215456,61994076921705994,230233824935887552,158110206950422870,541850409237674177,519251308850545144,591820326309002641,285666598436805980,220606315222182256,119473553449280300,263439185167307530,546191356612253633,224212873499454289,597220936676075276,600316107089791937,416794642661001153,417981676862687680,616237256651435732,140748926918812210,300787418070696458,627193724330705551,375083220851546437,189037086060541266,297607273590056641,710021090204028560,536932594592685464,36517498463768020,47894948947136448,684142587093181888,80513002622189969,203146324517093033,615516998335686849,23759581311364289],#[249265156901808320,334581915472411936,618613279339900908,233272749886599416,253540079535958680,519801175474779132,632624214820015473,365196831589697392,626598728619830791,449445766534351544,93575417288750004,430138144323870986,584953494650641800,49352077101008832,374654425543321608,269865728310957548,219075568522705833,437977864009650442,511761387484559209,341805772583617802,431565389139671192,474125191111696504,629024250808176380,164351052224932108,649933667174761049]]
def G7bank := ptrBank G8bank G7P 20 8 939
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7O := pageWord #[#[12394802101357568,21409706536873995,32681912643379222,46202617874908192,57475923495142445,72125829320074295,81141831116589122,84525034844004424,101425636672879694,111571946094817372,127348849190739044,135238958604997746,145380860308354172,152142864341665922,171299670479487118,185952879137420443,203984884877928616,217511093048898746,232156596530257093,241177004969509070,254698806492489943,265969914159011042,273858917613943020,286257022547253491,296396726306341118,309921830661269769,321192938329890067,333592144927557920,338100145826865448,350497152326483246,364018957072789818,382049864379606341,395574970884119891,406844973669254495,420367879000928618,441780889447688566,450797996130840970,463195000481927570,478971906800127392,485737211517906345,497005015278735793,510530118560969146,528561028015272393,544337932183889366,555607940341930468,568007144792115693,577022049227631097,586039155908679172],#[595054058193563146,601817160664761872,616469265511901719,633372071736941092,650277083435033141,663798886035953218,680706094602468943,690850200706185822,706629306047639145,725786111110666869,734802119358028420,748328326447909519,759596129134999195,765232233262517922,783260937245864618,793408344029849271,810311149180096192,815948353897186000,831723060115237589,840740163575057122,848631370351360747,863281274024614646,876806382677656319,891452985672740618,904978092179355419,926391102620870440,936536306088732472,945551211596942144,953441314563501897,968091221462176593,979361226394795870,999648333710341993,1006410339895340922,1012045341286857597,1027822244380678020,1036838250476357520,1051490357475178393,985572263]]
def G7seek := bucketStart G7O 512 10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7C0 : Array (List Nat) := #[[582976680407226187,12803316971715019,367523649143000255,54],[325906607680585377,700253053008920046,1034389940126541992,18],[1012197240406427140,781435268182610891,51798701870320042],[139098922877818759,161295133920006361,566261036900],[704776265997801687,785084169589984786,3456706104],[79061451011791393,568500657325482974,939723508249499410],[308901280751901372,846282404066695478,1010533568666526574],[333950691852631246,313710003076946887,1409803788],[471072934516944069,4462992547314061],[144178705940667884,340413240245412117,92147962178],[51090501448826341,166712296346482532,680535508398490],[472409403480930769,64260967962222627,6680814427],[1135190660448465975,186972305589010303,98056502814],[656959686379641782,458449298933208363,32316147],[35953173013118221,824514345188762188,3329807101176823],[44995717239469445,1003912432483489006,93617514],[18320393474560471,461148949733197968,649173972],[725237327637893509,613955444502995937,266557],[1090223227706506720,676461796296397845,153908001418191940,368508821120],[336859200782217598,171914079681495468,1622766208],[106459206657990927,402855415798026937,983853913970],[220557413630052478,631008093336194362,306523729313871015,89306],[664497835571221787,572640936517953120,20879616627283158],[295829404083298397,633257931239343229,11546457]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7C1 : Array (List Nat) := #[[833300409243522364,217344138635826468,574920948],[469384732060179236,892209193619212257,1033861723513167744,137],[691517480730117753,833322899646636268,50083125892376027],[278526829618588929,680376641387895277,13038763844692315],[472448353137131175,328463646573050888,13673624384507],[411115242964106936,671439429789945182,25623082456679],[759148539775540043,249207122930828386,102256750892901105],[772181720799173094,881267035372555746,535767970463],[259519506770042184,161405576751030917,213147],[855336975649577334,483669680135777876,12080750820],[870807594118997613,883315649432093267,10325882887],[708911055114539552,641895059934228402,4605035700],[601321640330879679,111467856308880805,250761802031137303,88],[1070103472780944541,1123726940931461604,387192678912472085],[992928090142783802,1105569831670720555,9213090788],[160851963780275691,33678181408172427],[523954490221026440,476194016654963420,3308],[278193288420368063,194140866414544179,957104],[1034783025368773192,408167037104855569,795715577],[569107845662734977,154662822846646218,769039947307341517,129557],[572833487964879493,1044978458794113337,24867468409],[305433843822467624,285475783806129076,26364639],[558777811341169306,429325956877439425,2069647],[337422488945639030,317537047935048455,10894716618]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7C2 : Array (List Nat) := #[[699683530455874353,922889037572582721,99274773258],[930823181568834535,925042795421093139,2831526792],[1048267057192625963,436120172741496009,692308841627698567,38],[96240832117636697,393273099956752579,72954009031],[107322352903314598,150363674470018878,2970642089],[1123759517929872455,829547209835292522,1072619739639],[114759425199717133,849021614275893911,896960404],[762504499286153036,656301750346876881,480124507685954331,3605],[720076628408440840,915858566066036698,13051963432213686],[589737878506936942,552491697645060272,672977162974584078],[687005423060573651,642171282464541149,5477040780615],[604594553543892211,855280563080061011,753619184893544006,3],[848253180496645577,1036205395072348886,15331],[753509420542475414,794432993004233555,1191890827],[469804314001227309,702385844814300555,863233],[1134366233440172620,4985261870145470,742127601246163578,22232],[37351847107620675,696975076394090762,11008422519959],[138803391374105308,665425093855310440,5519153471],[979690460296748387,67045904557809756],[525050335342820009,206951741719424533,201881],[212275357765221910,1008302937664689252,537],[797562744063326959,1057625891490803128,91610256456041011,466],[415095529201296612,85520093296002285,388794591],[870759240624758850,157374340896925678,21678332]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7C3 : Array (List Nat) := #[[532698377249733948,881071586363299025,1877118],[765203456827219408,1108831603112451081,99767],[443123659376342345,488760775046724328,553720890021],[918572416494549032,872046329301118345,825212769811450],[317451512289409525,78223859297811512,44548076878147348],[108798658367921055,879592074253053457,60388289],[1070024567906262264,1140505532391389888,361705940715066157,6084077280],[977420184526813707,419457267798081971,317640192],[981245207526714779,218639875238276244,691143048769994144,16],[570258833867111007,123137410643023322,1051946974781109145,199619581206],[264279947004886693,988789265185494381,1444],[1041490552039296783,1107624571975375315,2962071417302284],[344984822910892505,745506685522502419,224135078],[709717425970117580,835531094486094130,10614313550002863],[901425439441408994,49073658285356243,10933392440858768],[399301013207776236,214429388272512519,924072249356078775,269629848],[704049169990325422,201768735010642643,352739008246],[64013247712575148,429560055957142205,8578],[821003387211174580,414111314443501619,5840],[317074595320732238,899022863263392248,812569266],[934934158921445213,533644057222738348,403667103171424495,9],[790749034899126568,416593814864524767,2],[1046391160946613127,340609476360880511,195318],[408024699954527583,226979488891260375,428886457]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G7C4 : Array (List Nat) := #[[296833843394044219,282354819207331274,50291051904],[190509724298763187,757677644723279549,200046127614066571],[901171252394949761,289553075103489514,2928],[684719915273136958,922610119712288648,717245671232],[120871056875347047,56842679598194826,62206346656105],[240718151070983292,219774828560307],[83066136869345848,621737166454147640,2118501],[26305751974042981,585567958636320279,1568190997521],[40885860313259458,82409665112590158,7334],[90904012337871151,1146860172490509863,21457347745569231],[826478649654983827,132107714991158403,878028800],[342797031005346827,668696765181192286,189271164],[987463547716046747,1060631002918062882,600864290398466188,11979],[335305618255846128,1069559593531119275,249210655505268593],[274724525371055438,291829252352857022,435725676556551237],[52715400936520148,853682615301052034,10761656186],[399085610205885342,1015059243061294604,19438978],[953855351427746876,1103000071633364125,146688230216],[344505526108978469,115168599971015613,89437643033916],[649893514028873480,621433331532330738,74535989269],[47434449847961700,398084571473289884,29066118416407],[1065551801236626029,387622]]
def G7chunk := chunkAt #[G7C0,G7C1,G7C2,G7C3,G7C4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G6P := pageWord #[#[949247221208831755,966382833477879850,132593798194847284,22721455236217232,256746346072573542,220730414069310558,13116902582968073,1045980869328685339,1052226354582613304,601134078481611624,435749791167218877,712748010502582544,1009651584016232972,843373843600943263,747195134236910100,218948242999715728,1048346133960281532,731879581532791912,745701747279853201,400932105194473125,131468150944727568,163783808242594192,1121902212160194382,452120951574708911,4944258478340128,101379968519853742,293913903833416233,184931692181597890,75492756738819564,126737335569080875,1018625074153041930,775868598197463499,495446798711702307,218413842867512465,1110443298975149704,260130718244143879,577089678629599684,1064183323329039841,421607806890317834,597079385309827961,747109093952729089,1036151251318775707,147250242744507820,822024459653186186,687363475643236995,723314029411622152,400992923712652657,332105649132529449],#[318208181521088617,689396673257982514,1027422792357562457,295411850745529232,55326467747267354,687434491169088526,795770057065283729,651858530318107426,1019573338115125529,11476198420940552,845631030894447055,267418865235280684,75885046094055572,559823880814610774,930451162141123627,156317876054189304,650791730423236518,737133115479393073,1010505162630042964,414518920703712527,971697253841757252,318326486036777124,1083175372184044466,464127414104908841,149385192442749196,740345298]]
def G6bank := ptrBank G7bank G6P 18 8 245
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G6O := pageWord #[#[1083971156299809280,112978467274961152,587760571246320153,244112485018419858,452122747158017847,348137081243206772,890405782004585296,488243114141959701,899162426257338990,628402198206224375,907640894085238670,768596605968984585,844908387533631404,931326671695121387,637214077542846414,1053382915285441965,284274272898968812,3935]]
def G6seek := bucketStart G6O 128 8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G6C0 : Array (List Nat) := #[[173555246621055990,109925932893],[179500503472979241,2109288168956929],[59251370911137304,3622274006],[258855652540512626,52312120890615],[169615507753989028,95925712342300425],[976119578344078903,61741151515509680,71],[640854888816852191,148573761],[1119355205941869383,309159],[975922840646008159,98589692],[953961926252018553,56822710509],[631138093637795164,19390561],[36426623662160756,7149315247966],[950013612249021648,29170806391618],[84714489440337524,95686449],[1121755685768632864,55256448144856271],[630583144632998332,883329701153742209],[657678236506946513,216994624],[745436799879346801,104000288124],[1092153824540884289,1110472],[271322467285793354,1970157657],[1149163760976443753,5100040468709],[136141838958557888,5223794017],[1016156392367258614,114824],[565634070501235540,381092634]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G6C1 : Array (List Nat) := #[[903792477676029897,185453349303382735,3],[597486297159531932,6581345117],[333992976622131823,5975174714],[218556464310443632,1],[563570286545305048,279505],[1008016017343879637,222338941197543],[574159092954]]
def G6chunk := chunkAt #[G6C0,G6C1]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G5P := pageWord #[#[774812694334709440,866802928183155715,17743925899411552,574567857312762795,846723050817717770,46338516711545870,37880948321978697,501743167460124710,1109163187251081320,198678235516448930,27594007724463318,243302307233267724,677939389951145408,309851905371295908,733816994014699903,644198367956608672,474061080176381706,24092664971]]
def G5bank := ptrBank G6bank G5P 16 8 66
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G5O := pageWord #[#[589505842533974144,739831211333154025,880006008800635282,1170085980762337]]
def G5seek := bucketStart G5O 32 7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G5C0 : Array (List Nat) := #[[316626590692752724,2],[93514403932347442,1036116],[166443514428275198,3263917852865061],[328465249295277330,36949],[865750223639673181,451],[62303273705544723],[195997806083095939,1030832635],[125759412283366909,4606948],[4478827303]]
def G5chunk := chunkAt #[G5C0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G4P := pageWord #[#[523559159611012204,158193490067995024,427151037695539084,7155877953644]]
def G4bank := ptrBank G5bank G4P 15 8 15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G4O := pageWord #[#[68361479696]]
def G4seek := bucketStart G4O 8 4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G4C0 : Array (List Nat) := #[[225189149138270685,169126],[10727852094855825]]
def G4chunk := chunkAt #[G4C0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G3P := pageWord #[#[15154692179462]]
def G3bank := ptrBank G4bank G3P 11 7 4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G3O := pageWord #[#[256]]
def G3seek := bucketStart G3O 2 3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def G3C0 : Array (List Nat) := #[[8723685]]
def G3chunk := chunkAt #[G3C0]
def G3test := verifyPiece books G3bank (fun _ => none) (fun _ => 0) G3chunk 4 8
def G4test := verifyPiece books G4bank G3bank G3seek G4chunk 15 8
def G5test := verifyPiece books G5bank G4bank G4seek G5chunk 66 8
def G6test := verifyPiece books G6bank G5bank G5seek G6chunk 245 8
def G7test := verifyPiece books G7bank G6bank G6seek G7chunk 939 8
def G8test := verifyPiece books G8bank G7bank G7seek G8chunk 2591 8
def G9test := verifyPiece books G9bank G8bank G8seek G9chunk 3854 8
def G10test := verifyPiece books G10bank G9bank G9seek G10chunk 3016 8
def G11test := verifyPiece books G11bank G10bank G10seek G11chunk 945 8
def G12test := verifyPiece books G12bank G11bank G11seek G12chunk 78 8
def G13test := verifyPiece books G13bank G12bank G12seek G13chunk 3 8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G3h0 : Span G3test 0 1 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G3proof : ∀ i s, G3bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G3bank) (books := books) (seek := (fun _ => 0)) (data := G3chunk) (n := 4) (stride := 8) (ct := 1) (by decide) (by decide) (by intro i h; simp [G3bank,ptrBank,Nat.not_lt_of_ge h]) SixInputCompact.noNext G3h0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G4h0 : Span G4test 0 2 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G4proof : ∀ i s, G4bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G4bank) (books := books) (seek := G3seek) (data := G4chunk) (n := 15) (stride := 8) (ct := 2) (by decide) (by decide) (by intro i h; simp [G4bank,ptrBank,Nat.not_lt_of_ge h]) G3proof G4h0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G5h0 : Span G5test 0 9 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G5proof : ∀ i s, G5bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G5bank) (books := books) (seek := G4seek) (data := G5chunk) (n := 66) (stride := 8) (ct := 9) (by decide) (by decide) (by intro i h; simp [G5bank,ptrBank,Nat.not_lt_of_ge h]) G4proof G5h0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G6h0 : Span G6test 0 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G6h12 : Span G6test 12 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G6h24 : Span G6test 24 7 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G6proof : ∀ i s, G6bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G6bank) (books := books) (seek := G5seek) (data := G6chunk) (n := 245) (stride := 8) (ct := 31) (by decide) (by decide) (by intro i h; simp [G6bank,ptrBank,Nat.not_lt_of_ge h]) G5proof (spanAppend G6h0 (spanAppend G6h12 G6h24))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h0 : Span G7test 0 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h12 : Span G7test 12 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h24 : Span G7test 24 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h36 : Span G7test 36 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h48 : Span G7test 48 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h60 : Span G7test 60 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h72 : Span G7test 72 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h84 : Span G7test 84 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h96 : Span G7test 96 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7h108 : Span G7test 108 10 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G7proof : ∀ i s, G7bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G7bank) (books := books) (seek := G6seek) (data := G7chunk) (n := 939) (stride := 8) (ct := 118) (by decide) (by decide) (by intro i h; simp [G7bank,ptrBank,Nat.not_lt_of_ge h]) G6proof (spanAppend (spanAppend (spanAppend G7h0 G7h12) (spanAppend G7h24 (spanAppend G7h36 G7h48))) (spanAppend (spanAppend G7h60 G7h72) (spanAppend G7h84 (spanAppend G7h96 G7h108))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h0 : Span G8test 0 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h12 : Span G8test 12 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h24 : Span G8test 24 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h36 : Span G8test 36 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h48 : Span G8test 48 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h60 : Span G8test 60 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h72 : Span G8test 72 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h84 : Span G8test 84 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h96 : Span G8test 96 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h108 : Span G8test 108 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h120 : Span G8test 120 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h132 : Span G8test 132 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h144 : Span G8test 144 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h156 : Span G8test 156 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h168 : Span G8test 168 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h180 : Span G8test 180 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h192 : Span G8test 192 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h204 : Span G8test 204 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h216 : Span G8test 216 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h228 : Span G8test 228 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h240 : Span G8test 240 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h252 : Span G8test 252 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h264 : Span G8test 264 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h276 : Span G8test 276 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h288 : Span G8test 288 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h300 : Span G8test 300 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8h312 : Span G8test 312 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G8proof : ∀ i s, G8bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G8bank) (books := books) (seek := G7seek) (data := G8chunk) (n := 2591) (stride := 8) (ct := 324) (by decide) (by decide) (by intro i h; simp [G8bank,ptrBank,Nat.not_lt_of_ge h]) G7proof (spanAppend (spanAppend (spanAppend (spanAppend G8h0 (spanAppend G8h12 G8h24)) (spanAppend G8h36 (spanAppend G8h48 G8h60))) (spanAppend (spanAppend G8h72 (spanAppend G8h84 G8h96)) (spanAppend (spanAppend G8h108 G8h120) (spanAppend G8h132 G8h144)))) (spanAppend (spanAppend (spanAppend G8h156 (spanAppend G8h168 G8h180)) (spanAppend (spanAppend G8h192 G8h204) (spanAppend G8h216 G8h228))) (spanAppend (spanAppend G8h240 (spanAppend G8h252 G8h264)) (spanAppend (spanAppend G8h276 G8h288) (spanAppend G8h300 G8h312)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h0 : Span G9test 0 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h12 : Span G9test 12 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h24 : Span G9test 24 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h36 : Span G9test 36 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h48 : Span G9test 48 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h60 : Span G9test 60 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h72 : Span G9test 72 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h84 : Span G9test 84 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h96 : Span G9test 96 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h108 : Span G9test 108 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h120 : Span G9test 120 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h132 : Span G9test 132 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h144 : Span G9test 144 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h156 : Span G9test 156 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h168 : Span G9test 168 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h180 : Span G9test 180 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h192 : Span G9test 192 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h204 : Span G9test 204 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h216 : Span G9test 216 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h228 : Span G9test 228 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h240 : Span G9test 240 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h252 : Span G9test 252 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h264 : Span G9test 264 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h276 : Span G9test 276 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h288 : Span G9test 288 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h300 : Span G9test 300 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h312 : Span G9test 312 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h324 : Span G9test 324 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h336 : Span G9test 336 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h348 : Span G9test 348 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h360 : Span G9test 360 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h372 : Span G9test 372 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h384 : Span G9test 384 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h396 : Span G9test 396 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h408 : Span G9test 408 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h420 : Span G9test 420 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h432 : Span G9test 432 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h444 : Span G9test 444 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h456 : Span G9test 456 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h468 : Span G9test 468 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9h480 : Span G9test 480 2 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G9proof : ∀ i s, G9bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G9bank) (books := books) (seek := G8seek) (data := G9chunk) (n := 3854) (stride := 8) (ct := 482) (by decide) (by decide) (by intro i h; simp [G9bank,ptrBank,Nat.not_lt_of_ge h]) G8proof (spanAppend (spanAppend (spanAppend (spanAppend (spanAppend G9h0 G9h12) (spanAppend G9h24 (spanAppend G9h36 G9h48))) (spanAppend (spanAppend G9h60 G9h72) (spanAppend G9h84 (spanAppend G9h96 G9h108)))) (spanAppend (spanAppend (spanAppend G9h120 G9h132) (spanAppend G9h144 (spanAppend G9h156 G9h168))) (spanAppend (spanAppend G9h180 G9h192) (spanAppend G9h204 (spanAppend G9h216 G9h228))))) (spanAppend (spanAppend (spanAppend (spanAppend G9h240 G9h252) (spanAppend G9h264 (spanAppend G9h276 G9h288))) (spanAppend (spanAppend G9h300 G9h312) (spanAppend G9h324 (spanAppend G9h336 G9h348)))) (spanAppend (spanAppend (spanAppend G9h360 G9h372) (spanAppend G9h384 (spanAppend G9h396 G9h408))) (spanAppend (spanAppend G9h420 (spanAppend G9h432 G9h444)) (spanAppend G9h456 (spanAppend G9h468 G9h480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h0 : Span G10test 0 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h12 : Span G10test 12 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h24 : Span G10test 24 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h36 : Span G10test 36 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h48 : Span G10test 48 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h60 : Span G10test 60 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h72 : Span G10test 72 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h84 : Span G10test 84 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h96 : Span G10test 96 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h108 : Span G10test 108 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h120 : Span G10test 120 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h132 : Span G10test 132 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h144 : Span G10test 144 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h156 : Span G10test 156 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h168 : Span G10test 168 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h180 : Span G10test 180 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h192 : Span G10test 192 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h204 : Span G10test 204 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h216 : Span G10test 216 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h228 : Span G10test 228 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h240 : Span G10test 240 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h252 : Span G10test 252 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h264 : Span G10test 264 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h276 : Span G10test 276 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h288 : Span G10test 288 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h300 : Span G10test 300 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h312 : Span G10test 312 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h324 : Span G10test 324 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h336 : Span G10test 336 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h348 : Span G10test 348 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h360 : Span G10test 360 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10h372 : Span G10test 372 5 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G10proof : ∀ i s, G10bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G10bank) (books := books) (seek := G9seek) (data := G10chunk) (n := 3016) (stride := 8) (ct := 377) (by decide) (by decide) (by intro i h; simp [G10bank,ptrBank,Nat.not_lt_of_ge h]) G9proof (spanAppend (spanAppend (spanAppend (spanAppend (spanAppend G10h0 G10h12) (spanAppend G10h24 G10h36)) (spanAppend (spanAppend G10h48 G10h60) (spanAppend G10h72 G10h84))) (spanAppend (spanAppend (spanAppend G10h96 G10h108) (spanAppend G10h120 G10h132)) (spanAppend (spanAppend G10h144 G10h156) (spanAppend G10h168 G10h180)))) (spanAppend (spanAppend (spanAppend (spanAppend G10h192 G10h204) (spanAppend G10h216 G10h228)) (spanAppend (spanAppend G10h240 G10h252) (spanAppend G10h264 G10h276))) (spanAppend (spanAppend (spanAppend G10h288 G10h300) (spanAppend G10h312 G10h324)) (spanAppend (spanAppend G10h336 G10h348) (spanAppend G10h360 G10h372)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h0 : Span G11test 0 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h12 : Span G11test 12 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h24 : Span G11test 24 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h36 : Span G11test 36 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h48 : Span G11test 48 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h60 : Span G11test 60 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h72 : Span G11test 72 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h84 : Span G11test 84 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h96 : Span G11test 96 12 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11h108 : Span G11test 108 11 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G11proof : ∀ i s, G11bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G11bank) (books := books) (seek := G10seek) (data := G11chunk) (n := 945) (stride := 8) (ct := 119) (by decide) (by decide) (by intro i h; simp [G11bank,ptrBank,Nat.not_lt_of_ge h]) G10proof (spanAppend (spanAppend (spanAppend G11h0 G11h12) (spanAppend G11h24 (spanAppend G11h36 G11h48))) (spanAppend (spanAppend G11h60 G11h72) (spanAppend G11h84 (spanAppend G11h96 G11h108))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G12h0 : Span G12test 0 10 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G12proof : ∀ i s, G12bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G12bank) (books := books) (seek := G11seek) (data := G12chunk) (n := 78) (stride := 8) (ct := 10) (by decide) (by decide) (by intro i h; simp [G12bank,ptrBank,Nat.not_lt_of_ge h]) G11proof G12h0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G13h0 : Span G13test 0 1 := by
  intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem G13proof : ∀ i s, G13bank i = some s → ¬Possible full target s := by
  exact allPieces (bank := G13bank) (books := books) (seek := G12seek) (data := G13chunk) (n := 3) (stride := 8) (ct := 1) (by decide) (by decide) (by intro i h; simp [G13bank,Nat.not_lt_of_ge h]) G12proof G13h0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem root11 : ¬ Possible full target (rootState 11 2) := G13proof 0 _ (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem root10 : ¬ Possible full target (rootState 10 3) := G13proof 1 _ (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem root9 : ¬ Possible full target (rootState 9 4) := G13proof 2 _ (by decide +kernel)
end PEqualNP.Outside.V_meta_127462__k14.Streams62
namespace PEqualNP.Outside.V_meta_127462__k14
namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := (9872885456419391626 : Nat).testBit (tableIndex x)
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [13, 0]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem upper : HasCircuitSize 6 target 14 := by
  refine ⟨wit, ?_, by decide, ?_⟩
  · simp [FanInTwo, wit]
  · decide +kernel
end Upper
end PEqualNP.Outside.V_meta_127462__k14

theorem PEqualNP.Outside.V_meta_127462__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9872885456419391626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9872885456419391626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127462__k14.Upper.upper, PEqualNP.Outside.V_meta_127462__k14.Compact62.minimum PEqualNP.Outside.V_meta_127462__k14.Streams62.root11 PEqualNP.Outside.V_meta_127462__k14.Streams62.root10 PEqualNP.Outside.V_meta_127462__k14.Streams62.root9⟩

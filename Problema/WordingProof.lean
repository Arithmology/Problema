import Problema.Wording
/-!
Reading undoes writing, for every statement that `Wording.plainStatement` admits.
The definitions are in `Problema.Wording`. Nothing here has to be read to know
what a statement means.
-/

namespace Problema.Wording
/-- An expression ends where neither a letter nor an opening bracket follows. -/
def End : List Nat → Prop
  | [] => True
  | c :: _ => letter c = false ∧ c ≠ 40

theorem End.stop {k : List Nat} (h : End k) : Json.Stop k := by
  cases k with
  | nil => trivial
  | cons c k =>
    intro hc
    have : letter c = true := by simp [letter, hc.1, hc.2]
    simp [End, this] at h

theorem small_letter {c : Nat} (h : small c = true) : letter c = true := by simp [letter, h]

theorem span_all {p : Nat → Bool} {cs k : List Nat} (h : cs.all p = true)
    (hk : ∀ c r, k = c :: r → p c = false) : span p (cs ++ k) = (cs, k) := by
  induction cs with
  | nil =>
    cases k with
    | nil => rfl
    | cons c k => simp [span, hk c k rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [span, h.1, ih h.2]

theorem symbol_lookup {f s : Nat} (h : symbols.lookup f = some s) (k : List Nat) :
    symbol (Word.bytes s ++ k) = some (f, s, k) ∧ ∃ t, Word.bytes s = 32 :: t := by
  have : (f, s) ∈ symbols := by
    clear k
    revert h
    generalize symbols = l
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨a, b⟩ := a
      rw [List.lookup_cons]
      split <;> simp_all
  simp only [symbols, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, _, rfl⟩

theorem bytes_cons {w : Nat} (h : w ≠ 0) : ∃ c cs, Word.bytes w = c :: cs := by
  rw [Word.bytes_eq, ite_eq_right h]
  exact ⟨_, _, rfl⟩

/-- No expression begins with a closing bracket. -/
theorem expr_head {d : Data} (h : plain d = true) :
    ∃ c cs, expr d = c :: cs ∧ c ≠ 41 ∧ c ≠ 93 := by
  match d with
  | .word w => exact ⟨_, _, by rw [expr, Json.quote], by decide, by decide⟩
  | .int i =>
    cases i with
    | ofNat n =>
      obtain ⟨c, cs, hd, h48, h57⟩ := Json.digits_head n
      exact ⟨c, cs, by rw [expr, Json.number, hd], by omega, by omega⟩
    | negSucc n => exact ⟨_, _, by rw [expr, Json.number], by decide, by decide⟩
  | .bool b => cases b <;> exact ⟨_, _, by rw [expr, Json.truth]; rfl, by decide, by decide⟩
  | .object _ => simp [plain] at h
  | .list .nil => simp [plain] at h
  | .list (.cons (.word f) xs) =>
    rw [expr]
    rw [plain] at h
    split
    · rename_i hv
      rw [ite_eq_left hv] at h
      match xs with
      | .cons (.word v) .nil => exact ⟨_, _, rfl, by decide, by decide⟩
      | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _
      | .cons (.word _) (.cons _ _) => simp [named] at h
    · rename_i hv
      rw [ite_eq_right hv] at h
      split
      · rename_i ht
        rw [ite_eq_left ht] at h
        match xs with
        | .cons (.list xs) (.cons rows .nil) => exact ⟨_, _, by rw [table]; rfl, by decide, by decide⟩
        | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.word _) _ | .cons (.object _) _
        | .cons (.list _) .nil | .cons (.list _) (.cons _ (.cons _ _)) => simp [tabular] at h
      · rename_i ht
        rw [ite_eq_right ht] at h
        split
        · exact ⟨_, _, rfl, by decide, by decide⟩
        · rename_i hs
          simp only [hs, Bool.and_eq_true] at h
          obtain ⟨⟨⟨h, h0⟩, -⟩, -⟩ := h
          obtain ⟨c, cs, hc⟩ := bytes_cons (w := f) (by rintro rfl; simp at h0)
          rw [all, hc, List.all_cons, Bool.and_eq_true] at h
          have hc' : small c = true := h.1
          simp only [small, Bool.and_eq_true, Nat.ble_eq] at hc'
          exact ⟨c, cs ++ 40 :: chain w!", " 41 true xs, by rw [hc, List.cons_append], by omega,
            by omega⟩
  | .list (.cons (.int _) _) => simp [plain] at h
  | .list (.cons (.bool _) _) => simp [plain] at h
  | .list (.cons (.list _) _) => simp [plain] at h
  | .list (.cons (.object _) _) => simp [plain] at h

theorem span_letters {v : Nat} {k : List Nat} (h : all letter v = true) (hk : End k) :
    span letter (Word.bytes v ++ k) = (Word.bytes v, k) := by
  refine span_all h fun c r hc => ?_
  subst hc
  exact hk.1

/-- The start of a call: an operator and an opening bracket. -/
theorem span_call {f : Nat} (h : all small f = true) (h0 : f ≠ 0) (k : List Nat) :
    ∃ w ws, Word.bytes f = w :: ws ∧ span small (w :: (ws ++ 40 :: k)) = (w :: ws, 40 :: k) ∧
      w ≠ 36 ∧ w ≠ 40 := by
  obtain ⟨w, ws, hw⟩ := bytes_cons h0
  have := span_all (p := small) (k := 40 :: k) h (by rintro c r ⟨⟩; rfl)
  rw [hw, List.cons_append] at this
  rw [all, hw, List.all_cons, Bool.and_eq_true] at h
  have hc : small w = true := h.1
  simp only [small, Bool.and_eq_true, Nat.ble_eq] at hc
  exact ⟨w, ws, hw, this, by omega, by omega⟩

/-- A string, a number or a truth value is no call. -/
theorem term_atom {c : Nat} {cs : List Nat} {r : Option (Data × List Nat)} (f : Nat)
    (h36 : c ≠ 36) (h40 : c ≠ 40) (hs : ∀ w r, span small (c :: cs) = (w, 40 :: r) → w = [])
    (h : Json.atom (c :: cs) = r) : term (f + 1) (c :: cs) = r := by
  rw [term, ite_eq_right h36, ite_eq_right h40]
  split
  · rename_i w ws r hw
    exact absurd (hs _ _ hw) (List.cons_ne_nil _ _)
  · exact h

theorem span_other {c : Nat} (h : small c = false) (cs : List Nat) :
    span small (c :: cs) = ([], c :: cs) := by simp [span, h]

theorem small_end {k : List Nat} (h : End k) (c : Nat) (r : List Nat) (hk : k = c :: r) :
    small c = false := by
  subst hk
  cases hc : small c
  · rfl
  · exact absurd (small_letter hc) (by simp [h.1])

theorem term_string (w f : Nat) (k : List Nat) :
    term (f + 1) (Json.quote w ++ k) = some (.word w, k) :=
  term_atom f (by decide) (by decide) (fun _ _ h => by rw [span_other rfl] at h; exact (Prod.mk.inj h).1.symm)
    (Json.atom_word w k)

theorem term_truth (b : Bool) (f : Nat) {k : List Nat} (hk : End k) :
    term (f + 1) (Json.truth b ++ k) = some (.bool b, k) := by
  have h : ∀ w r, span small (Json.truth b ++ k) = (w, 40 :: r) → w = [] := by
    intro w r h
    rw [span_all (by cases b <;> decide) (small_end hk)] at h
    simp only [Prod.mk.injEq] at h
    rw [h.2] at hk
    exact absurd rfl hk.2
  cases b
  · exact term_atom f (by decide) (by decide) h (Json.atom_truth false k)
  · exact term_atom f (by decide) (by decide) h (Json.atom_truth true k)

theorem term_number (i : Int) (f : Nat) {k : List Nat} (hk : End k) :
    term (f + 1) (Json.number i ++ k) = some (.int i, k) := by
  have h := Json.atom_number i hk.stop
  obtain ⟨c, cs, hi, h1, h2, h3⟩ : ∃ c cs, Json.number i = c :: cs ∧ c ≠ 36 ∧ c ≠ 40 ∧
      small c = false := by
    cases i with
    | ofNat n =>
      obtain ⟨c, cs, hd, h48, h57⟩ := Json.digits_head n
      refine ⟨c, cs, hd, by omega, by omega, ?_⟩
      simp [small]; omega
    | negSucc n => exact ⟨_, _, rfl, by decide, by decide, rfl⟩
  rw [hi, List.cons_append] at h ⊢
  exact term_atom f h1 h2 (fun _ _ h => by rw [span_other h3] at h; exact (Prod.mk.inj h).1.symm) h

/-- What stands between arguments is no bracket, and no name runs into it. -/
structure Separator (sep close : Nat) : Prop where
  first : ∃ c cs, Word.bytes sep = c :: cs ∧ c ≠ close ∧ letter c = false ∧ c ≠ 40
  last : letter close = false ∧ close ≠ 40 ∧ (close = 41 ∨ close = 93)

theorem comma_round : Separator w!", " 41 :=
  ⟨⟨44, [32], rfl, by decide, rfl, by decide⟩, rfl, by decide, .inl rfl⟩
theorem comma_square : Separator w!", " 93 :=
  ⟨⟨44, [32], rfl, by decide, rfl, by decide⟩, rfl, by decide, .inr rfl⟩
theorem symbol_round {f s : Nat} (h : symbols.lookup f = some s) : Separator s 41 := by
  obtain ⟨t, ht⟩ := (symbol_lookup h []).2
  exact ⟨⟨32, t, ht, by decide, rfl, by decide⟩, rfl, by decide, .inl rfl⟩

theorem end_chain {sep close : Nat} (h : Separator sep close) (xs : Items) (k : List Nat) :
    End (chain sep close false xs ++ k) := by
  obtain ⟨⟨c, cs, hc, -, h1, h2⟩, h3, h4, -⟩ := h
  cases xs with
  | nil => exact ⟨h3, h4⟩
  | cons x xs => rw [chain]; simp only [hc, Bool.false_eq_true, ite_false]; exact ⟨h1, h2⟩

theorem open_argument {sep close : Nat} (h : Separator sep close) (first : Bool) {x : Data}
    (hx : plain x = true) (k : List Nat) :
    strip [close] ((if first then [] else Word.bytes sep) ++ (expr x ++ k)) = none := by
  obtain ⟨⟨c, cs, hc, h1, -, -⟩, -, -, h4⟩ := h
  cases first
  · simp [hc, strip, Ne.symm h1]
  · obtain ⟨c, cs, hx, h41, h93⟩ := expr_head hx
    have : close ≠ c := by rcases h4 with rfl | rfl <;> omega
    simp [hx, strip, this]

theorem chain_length (sep close : Nat) (first : Bool) (xs : Items) :
    0 < (chain sep close first xs).length := by
  induction xs using Items.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True)
    generalizing first with
  | nil => simp [chain]
  | cons x xs _ ih =>
    have := ih false
    simp only [chain, List.length_append]
    omega
  | _ => trivial

mutual
theorem term_expr (d : Data) (f : Nat) (k : List Nat) (hp : plain d = true)
    (hf : (expr d).length ≤ f) (hk : End k) : term f (expr d ++ k) = some (d, k) := by
  match f with
  | 0 =>
    obtain ⟨c, cs, hc, -⟩ := expr_head hp
    simp [hc] at hf
  | f + 1 =>
    match d with
    | .word w => exact term_string w f k
    | .int i => exact term_number i f hk
    | .bool b => exact term_truth b f hk
    | .object _ => simp [plain] at hp
    | .list .nil => simp [plain] at hp
    | .list (.cons (.int _) _) => simp [plain] at hp
    | .list (.cons (.bool _) _) => simp [plain] at hp
    | .list (.cons (.list _) _) => simp [plain] at hp
    | .list (.cons (.object _) _) => simp [plain] at hp
    | .list (.cons (.word g) xs) =>
      rw [expr] at hf ⊢
      rw [plain] at hp
      split at hf
      · rename_i hv
        rw [ite_eq_left hv] at hp ⊢
        subst hv
        match xs with
        | .cons (.word v) .nil =>
          rw [name, List.cons_append, term, ite_eq_left rfl, span_letters hp hk, Word.pack_bytes]
        | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _
        | .cons (.word _) (.cons _ _) => simp [named] at hp
      · rename_i hv
        rw [ite_eq_right hv] at hp ⊢
        split at hf
        · rename_i ht
          rw [ite_eq_left ht] at hp ⊢
          subst ht
          exact term_table xs f k hp (by omega)
        · rename_i ht
          rw [ite_eq_right ht] at hp ⊢
          split at hf
          · rename_i s hs
            simp only [hs, Bool.and_eq_true] at hp ⊢
            match xs with
            | .nil => simp [several] at hp
            | .cons _ .nil => simp [several] at hp
            | .cons x (.cons y ys) =>
              have hsep := symbol_round hs
              have hq := hp.2
              rw [plains, Bool.and_eq_true] at hq
              have hl := chain_length s 41 false (.cons y ys)
              simp only [chain, List.length_cons, List.length_append] at hf hl
              rw [chain, ite_eq_left rfl, List.nil_append, List.cons_append, List.append_assoc, term,
                ite_eq_right (by decide), ite_eq_left rfl,
                term_expr x f _ hq.1 (by omega) (end_chain hsep _ k)]
              have e : chain s 41 false (.cons y ys) ++ k =
                  Word.bytes s ++ (chain s 41 true (.cons y ys) ++ k) := by simp [chain]
              rw [e]
              simp [(symbol_lookup hs _).1, arguments_chain hsep true (.cons y ys) f k hq.2
                (by simp only [chain, List.length_append, ite_true, List.length_nil]; omega)]
          · rename_i hs
            simp only [hs, Bool.and_eq_true] at hp ⊢
            obtain ⟨⟨⟨hp, h0⟩, ha⟩, hq⟩ := hp
            obtain ⟨w, ws, hw, hr, h1, h2⟩ := span_call hp (by rintro rfl; simp at h0)
              (chain w!", " 41 true xs ++ k)
            have hg : Word.pack (w :: ws) = g := by rw [← hw, Word.pack_bytes]
            simp only [hw, List.length_append, List.length_cons] at hf
            rw [hw, List.append_assoc, List.cons_append, List.cons_append, term, ite_eq_right h1,
              ite_eq_right h2, hr]
            simp only [hg]
            rw [ite_eq_right (by rintro rfl; simp at ha)]
            simp [arguments_chain comma_round true xs f k hq (by omega)]
theorem term_table (xs : Items) (f : Nat) (k : List Nat) (hp : tabular xs = true)
    (hf : (table xs).length ≤ f + 1) :
    term (f + 1) (table xs ++ k) = some (.list (.cons (.word w!"table") xs), k) := by
  match xs with
  | .cons (.list xs) (.cons rows .nil) =>
    have hb : t!"allowed([" = t!"allowed" ++ 40 :: [91] := rfl
    rw [table, hb] at hf ⊢
    have hw : t!"allowed" = 97 :: [108, 108, 111, 119, 101, 100] := rfl
    simp only [hw, List.length_append, List.length_cons, List.length_nil] at hf
    have hr : ∀ r, span small (97 :: ([108, 108, 111, 119, 101, 100] ++ 40 :: r)) =
        (97 :: [108, 108, 111, 119, 101, 100], 40 :: r) := fun _ => rfl
    have hc : End (t!", " ++ (Json.write true rows ++ [41]) ++ k) := ⟨rfl, by decide⟩
    simp only [hw, List.append_assoc, List.cons_append, List.nil_append] at hr hc ⊢
    rw [term, ite_eq_right (by decide), ite_eq_right (by decide), hr]
    simp only [show Word.pack [97, 108, 108, 111, 119, 101, 100] = w!"allowed" from rfl, ite_true]
    have h1 := arguments_chain comma_square true xs f
      (t!", " ++ (Json.write true rows ++ (41 :: k))) hp (by omega)
    have h2 := Json.value_write true rows f (41 :: k) (by omega) (by simp [Json.Stop])
    simp [strip, h1, strip_append, h2]
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.word _) _ | .cons (.object _) _
  | .cons (.list _) .nil | .cons (.list _) (.cons _ (.cons _ _)) => simp [tabular] at hp
theorem arguments_chain {sep close : Nat} (h : Separator sep close) (first : Bool) (xs : Items)
    (f : Nat) (k : List Nat) (hp : plains xs = true) (hf : (chain sep close first xs).length ≤ f) :
    arguments sep close first f (chain sep close first xs ++ k) = some (xs, k) := by
  match f, xs with
  | 0, xs => have := chain_length sep close first xs; omega
  | f + 1, .nil => simp [chain, arguments, strip]
  | f + 1, .cons x xs =>
    rw [plains, Bool.and_eq_true] at hp
    obtain ⟨c, cs, hc, -⟩ := expr_head hp.1
    have hx : 0 < (expr x).length := by simp [hc]
    have hm := chain_length sep close false xs
    simp only [chain, List.length_append] at hf
    rw [chain, List.append_assoc, List.append_assoc, arguments, open_argument h first hp.1]
    simp [strip_append, term_expr x f _ hp.1 (by omega) (end_chain h xs k),
      arguments_chain h false xs f k hp.2 (by omega)]
end

/-- Two texts that differ before either ends. -/
def apart : List Nat → List Nat → Bool
  | a :: as, b :: bs => !Nat.beq a b || apart as bs
  | _, _ => false

theorem strip_apart {a b : List Nat} (h : apart a b = true) (k : List Nat) :
    strip a (b ++ k) = none := by
  induction a generalizing b with
  | nil => simp [apart] at h
  | cons x a ih =>
    cases b with
    | nil => simp [apart] at h
    | cons y b =>
      rw [List.cons_append, strip]
      split
      · subst y
        exact ih (by simpa [apart] using h)
      · rfl

theorem append_ne {a b : List Nat} (h : apart a b = true) (k : List Nat) : ¬ b ++ k = a := by
  intro e
  have h1 := strip_apart h k
  have h2 := strip_append a []
  rw [e] at h1
  rw [List.append_nil, h1] at h2
  cases h2

theorem skip_line {t : List Nat} (h : ∀ c ∈ t, c ≠ 10) (k : List Nat) :
    skip (t ++ 10 :: k) = k := by
  induction t with
  | nil => simp [skip]
  | cons c t ih =>
    simp [skip, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The lowest bit of each of `n` bytes. -/
def ones : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + 256 * ones n

theorem ones_eq (n : Nat) : (256 ^ n - 1) / 255 = ones n := by
  have : ∀ n, 255 * ones n + 1 = 256 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ, ← ih, ones]; omega
  have := this n
  omega

/-- A word of at most 1024 ASCII letters without a line break. A few operations on
one number decide it: a byte is a line break if exclusive or with 10 leaves nothing. -/
def oneLine (w : Nat) : Bool :=
  let o := (256 ^ 1024 - 1) / 255
  Nat.blt w (256 ^ 1024) && Nat.beq (w &&& 128 * o) 0 &&
    Nat.beq (((w ^^^ 10 * o) + 127 * o) &&& 128 * o) (128 * o)

theorem split_byte {a b c d : Nat} (ha : a < 256) (hc : c < 256) (h : a + 256 * b = c + 256 * d) :
    a = c ∧ b = d := by omega

/-- Bit operations work byte by byte. -/
theorem land_byte {a c : Nat} (b d : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * b) &&& (c + 256 * d) = (a &&& c) + 256 * (b &&& d) := by
  have h := Nat.and_lt_two_pow (n := 8) a hc
  have hm := Nat.and_mod_two_pow (a := a + 256 * b) (b := c + 256 * d) (n := 8)
  have hd := Nat.and_div_two_pow (a := a + 256 * b) (b := c + 256 * d) (n := 8)
  rw [show (a + 256 * b) % 2 ^ 8 = a by omega, show (c + 256 * d) % 2 ^ 8 = c by omega] at hm
  rw [show (a + 256 * b) / 2 ^ 8 = b by omega, show (c + 256 * d) / 2 ^ 8 = d by omega] at hd
  rw [← hm, ← hd]
  exact (Nat.mod_add_div _ 256).symm

theorem xor_byte {a c : Nat} (b d : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * b) ^^^ (c + 256 * d) = (a ^^^ c) + 256 * (b ^^^ d) := by
  have hm := Nat.xor_mod_two_pow (a := a + 256 * b) (b := c + 256 * d) (n := 8)
  have hd := Nat.xor_div_two_pow (a := a + 256 * b) (b := c + 256 * d) (n := 8)
  rw [show (a + 256 * b) % 2 ^ 8 = a by omega, show (c + 256 * d) % 2 ^ 8 = c by omega] at hm
  rw [show (a + 256 * b) / 2 ^ 8 = b by omega, show (c + 256 * d) / 2 ^ 8 = d by omega] at hd
  rw [← hm, ← hd]
  exact (Nat.mod_add_div _ 256).symm

theorem low_byte {a : Nat} (ha : a < 256) (h : a &&& 128 = 0) : a < 128 := by
  have h7 := congrArg (·.testBit 7) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at h7
  rw [show (128 : Nat).testBit 7 = true from rfl, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_false_iff_not] at h7
  omega

theorem ones_mul (k n : Nat) : k * ones (n + 1) = k + 256 * (k * ones n) := by
  rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem byte_split (w : Nat) : w = w % 256 + 256 * (w / 256) := (Nat.mod_add_div w 256).symm

/-- No byte of `w` has its highest bit set. -/
theorem low_bytes (n : Nat) {w : Nat} (hw : w < 256 ^ n) (h : w &&& 128 * ones n = 0) :
    ∀ c ∈ Word.bytes w, c < 128 := by
  induction n generalizing w with
  | zero =>
    obtain rfl : w = 0 := by simpa using hw
    simp [Word.bytes_eq]
  | succ n ih =>
    have hm := Nat.mod_lt w (by decide : 0 < 256)
    rw [ones_mul, byte_split w, land_byte _ _ hm (by decide)] at h
    obtain ⟨h1, h2⟩ := split_byte (d := 0) (Nat.lt_of_le_of_lt Nat.and_le_left hm) (by decide) h
    rw [Word.bytes_eq]
    split
    · simp
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact low_byte hm h1
      · exact ih (Nat.div_lt_of_lt_mul (Nat.pow_succ' ▸ hw)) h2 c hc

/-- No byte of `w` is a line break. -/
theorem line_bytes (n : Nat) {w : Nat} (hw : w < 256 ^ n) (hl : w &&& 128 * ones n = 0)
    (h : ((w ^^^ 10 * ones n) + 127 * ones n) &&& 128 * ones n = 128 * ones n) :
    ∀ c ∈ Word.bytes w, c ≠ 10 := by
  induction n generalizing w with
  | zero =>
    obtain rfl : w = 0 := by simpa using hw
    simp [Word.bytes_eq]
  | succ n ih =>
    have hm := Nat.mod_lt w (by decide : 0 < 256)
    rw [ones_mul, byte_split w, land_byte _ _ hm (by decide)] at hl
    obtain ⟨h1, h2⟩ := split_byte (d := 0) (Nat.lt_of_le_of_lt Nat.and_le_left hm) (by decide) hl
    have h1 := low_byte hm h1
    have hx : (w % 256 ^^^ 10) < 128 := Nat.xor_lt_two_pow (n := 7) h1 (by decide)
    rw [ones_mul 128, ones_mul 127, ones_mul 10, byte_split w, xor_byte _ _ hm (by decide),
      Nat.add_add_add_comm, ← Nat.mul_add, land_byte _ _ (by omega) (by decide)] at h
    obtain ⟨h3, h4⟩ := split_byte (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide) h
    rw [Word.bytes_eq]
    split
    · simp
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · intro e
        rw [e] at h3
        cases h3
      · exact ih (Nat.div_lt_of_lt_mul (Nat.pow_succ' ▸ hw)) h2 h4 c hc
theorem oneLine_bytes {w : Nat} (h : oneLine w = true) :
    ∀ c ∈ Word.bytes w, c ≠ 10 ∧ c < 128 := by
  simp only [oneLine, ones_eq, Bool.and_eq_true] at h
  have hw : w < 256 ^ 1024 := by simpa only [Nat.blt_eq] using h.1.1
  have hl := Nat.eq_of_beq_eq_true h.1.2
  exact fun c hc => ⟨line_bytes _ hw hl (Nat.eq_of_beq_eq_true h.2) c hc, low_bytes _ hw hl c hc⟩

/-- No opening line of a rational family starts like the line of another scope. -/
def apartAll (t : List Nat) : Bool :=
  apart t!"Choose a named assignment.\n" t && apart t!"Choose an integer assignment.\n" t &&
  apart t!"Choose a Boolean assignment.\n" t && apart t!"Choose sets and relations.\n" t &&
  apart t!"Let $x be any integer.\n" t &&
  apart t!"Let $x be any rational number. An equation with an undefined quotient is false.\n" t &&
  apart t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n" t

/-- A word without a line break, in any script. -/
def unbroken (w : Nat) : Bool := (Word.bytes w).all fun c => !Nat.beq c 10

theorem unbroken_bytes {w : Nat} (h : unbroken w = true) : ∀ c ∈ Word.bytes w, c ≠ 10 := by
  intro c hc e
  have := List.all_eq_true.1 h c hc
  rw [e] at this
  exact absurd this (by decide)

theorem openings_checked :
    openings.all (fun o => unbroken o.2 && apartAll (Word.bytes o.2)) = true := by decide +kernel

theorem design_checked : unbroken design && apartAll (Word.bytes design) = true := by
  decide +kernel

theorem opening_checked {f t : Nat} (h : openings.lookup f = some t) :
    (∀ c ∈ Word.bytes t, c ≠ 10) ∧ apartAll (Word.bytes t) = true := by
  have hm : ∀ (l : List (Nat × Nat)), l.lookup f = some t →
      l.all (fun o => unbroken o.2 && apartAll (Word.bytes o.2)) = true →
        unbroken t = true ∧ apartAll (Word.bytes t) = true := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      obtain ⟨b, u⟩ := o
      rw [List.lookup_cons, List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
      split
      · rintro ⟨⟩ ⟨h, -⟩; exact h
      · exact fun h1 h2 => ih h1 h2.2
  have := hm _ h openings_checked
  exact ⟨unbroken_bytes this.1, this.2⟩

theorem line_checked {rule : Data} {t : Nat} (h : line rule = some t) :
    (∀ c ∈ Word.bytes t, c ≠ 10) ∧ apartAll (Word.bytes t) = true := by
  unfold line at h
  cases hl : listed rule
  · rw [hl, Bool.cond_false] at h
    exact opening_checked h
  · rw [hl, Bool.cond_true, Option.some.injEq] at h
    subst h
    have := design_checked
    rw [Bool.and_eq_true] at this
    exact ⟨unbroken_bytes this.1, this.2⟩

theorem name_read {n : Nat} {k : List Nat} (h : all letter n = true)
    (hk : ∀ c r, k = c :: r → letter c = false) :
    Word.pack (span letter (Word.bytes n ++ k)).1 = n ∧
      (span letter (Word.bytes n ++ k)).2 = k := by
  rw [span_all h hk]
  exact ⟨Word.pack_bytes n, rfl⟩

theorem endpoint_read {a : Data} (h : plainEnd a = true) (k : List Nat) :
    readEndpoint (endpoint a ++ 46 :: k) = some (a, 46 :: k) := by
  match a with
  | .int i =>
    have hi := Json.atom_number i (k := 46 :: k) (by simp [Json.Stop])
    obtain ⟨c, cs, hd, h1⟩ : ∃ c cs, Json.number i = c :: cs ∧ c ≠ 36 := by
      cases i with
      | ofNat n =>
        obtain ⟨c, cs, hd, h48, h57⟩ := Json.digits_head n
        exact ⟨c, cs, hd, by omega⟩
      | negSucc n => exact ⟨_, _, rfl, by decide⟩
    rw [hd, List.cons_append] at hi
    rw [endpoint, hd, List.cons_append, readEndpoint, hi]
    rintro _ ⟨⟩
    exact h1 rfl
  | .word w =>
    simp only [plainEnd, Bool.and_eq_true, Nat.beq_eq] at h
    have hw : w ≠ 0 := by rintro rfl; simp at h
    have hb : Word.bytes w = 36 :: Word.bytes (w / 256) := by
      rw [Word.bytes_eq, ite_eq_right hw, h.1]
    have := name_read h.2 (k := 46 :: k) (by rintro c r ⟨⟩; rfl)
    rw [endpoint, hb, List.cons_append, readEndpoint, this.2, Word.pack, this.1]
    congr 3
    omega
  | .bool _ | .list _ | .object _ => simp [plainEnd] at h

theorem values_read {d : Data} (h : plainValues d = true) (f : Nat) (k : List Nat)
    (hf : (values d).length ≤ f) :
    readValues f (values d ++ (t!".\n" ++ k)) = some (d, t!".\n" ++ k) := by
  match d with
  | .list xs =>
    have := Json.value_write true (.list xs) f (t!".\n" ++ k) hf
      (show ¬ (48 ≤ 46 ∧ 46 ≤ 57) by decide)
    have e : values (.list xs) = 91 :: Json.items true true xs := by
      rw [values, Json.write]
      intros; contradiction
    rw [Json.write, List.cons_append] at this
    rw [e, List.cons_append, readValues, this]
  | .object (.cons n (.list (.cons a (.cons b .nil))) .nil) =>
    simp only [plainValues, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    have h1 := endpoint_read ha (46 :: (endpoint b ++ (t!".\n" ++ k)))
    have h2 := endpoint_read hb (10 :: k)
    have e : ∀ r, t!".." ++ r = 46 :: 46 :: r := fun _ => rfl
    have e' : ∀ r, t!".\n" ++ r = 46 :: 10 :: r := fun _ => rfl
    rw [values, List.append_assoc, List.append_assoc]
    simp only [e, e'] at *
    rw [readValues, h1]
    · simp [show t!".." = [46, 46] from rfl, strip, h2]
    · intro cs hc
      rw [hc] at h1
      simp [readEndpoint, Json.atom] at h1
  | .word _ | .int _ | .bool _ | .object .nil | .object (.cons _ (.word _) _)
  | .object (.cons _ (.int _) _) | .object (.cons _ (.bool _) _) | .object (.cons _ (.object _) _)
  | .object (.cons _ (.list .nil) _) | .object (.cons _ (.list (.cons _ .nil)) _)
  | .object (.cons _ (.list (.cons _ (.cons _ (.cons _ _)))) _)
  | .object (.cons _ (.list (.cons _ (.cons _ .nil))) (.cons _ _ _)) => simp [plainValues] at h

theorem domains_read (ds : Fields) (h : plainDomains ds = true) (f : Nat) (k : List Nat)
    (hf : (domains ds).length < f) :
    readDomains f (domains ds ++ (t!"Require " ++ k)) = some (ds, k) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  match ds with
  | .nil => simp [domains, readDomains, strip_append]
  | .cons n d ds =>
    simp only [plainDomains, Bool.and_eq_true] at h
    simp only [domains, List.length_append] at hf
    have hl : (t!"Let $").length = 5 := rfl
    have h1 := name_read h.1.1 (k := t!" range over " ++ (values d ++ (t!".\n" ++ (domains ds ++
      (t!"Require " ++ k))))) (by rintro c r ⟨⟩; rfl)
    have h2 := values_read h.1.2 f (domains ds ++ (t!"Require " ++ k)) (by omega)
    have h3 := domains_read ds h.2 f k (by omega)
    have h4 := strip_apart (a := t!"Require ") (b := t!"Let $") rfl
    simp only [domains, List.append_assoc, readDomains, h4]
    simp [strip_append, h1.1, h1.2, h2, h3]

theorem names_read {kind : Nat} (hk : ∃ t, Word.bytes kind = 32 :: t) (ns : Items)
    (h : plainNames ns = true) (f : Nat) (k : List Nat) (hf : (names kind ns).length < f) :
    readNames kind f (names kind ns ++ (t!"Require " ++ k)) = some (ns, k) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  match ns with
  | .nil => simp [names, readNames, strip_append]
  | .cons (.word n) ns =>
    simp only [plainNames, Bool.and_eq_true] at h
    simp only [names, List.length_append] at hf
    have hl : (t!"Let $").length = 5 := rfl
    have h1 := name_read h.1.2 (k := Word.bytes kind ++ (names kind ns ++ (t!"Require " ++ k)))
      (by obtain ⟨t, ht⟩ := hk; rw [ht]; rintro c r ⟨⟩; rfl)
    have h3 := names_read hk ns h.2 f k (by omega)
    have h4 := strip_apart (a := t!"Require ") (b := t!"Let $") rfl
    simp only [names, List.append_assoc, readNames, h4]
    simp [strip_append, h1.1, h1.2, h3]
  | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ =>
    simp [plainNames] at h

theorem axes_end (ns : Items) (k : List Nat) (c : Nat) (r : List Nat)
    (h : axes false ns ++ k = c :: r) : letter c = false := by
  match ns with
  | .cons (.word n) ns => simp only [axes] at h; cases h; rfl
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ =>
    cases h; rfl

theorem axes_read (first : Bool) (ns : Items) (h : plainNames ns = true) (f : Nat) (k : List Nat)
    (hf : (axes first ns).length < f) : readAxes first f (axes first ns ++ k) = some (ns, k) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  match ns with
  | .nil => simp [axes, readAxes, strip_append]
  | .cons (.word n) ns =>
    simp only [plainNames, Bool.and_eq_true] at h
    simp only [axes, List.length_append] at hf
    have h1 := name_read h.1.2 (k := axes false ns ++ k) (axes_end ns k)
    obtain ⟨c, cs, hc⟩ := bytes_cons (w := n) (by rintro rfl; simp at h)
    have h4 : strip t!".\n" (axes first (.cons (.word n) ns) ++ k) = none := by
      have hn : c ≠ 46 := by
        rintro rfl
        have := h.1.2
        rw [all, hc] at this
        simp [letter, small] at this
      cases first
      · rfl
      · simp only [axes, ite_true, List.nil_append, hc, List.cons_append]
        exact ite_eq_right (Ne.symm hn)
    have hl : 0 < (Word.bytes n).length := by simp [hc]
    have h3 := axes_read false ns h.2 f k (by omega)
    rw [readAxes, h4]
    simp only [axes, List.append_assoc]
    simp [strip_append, h1.1, h1.2, h3]
  | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ =>
    simp [plainNames] at h

theorem axes_length (first : Bool) (ns : Items) : 0 < (axes first ns).length := by
  match ns with
  | .cons (.word n) ns =>
    have := axes_length false ns
    simp only [axes, List.length_append]; omega
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ =>
    exact (by decide : 0 < (t!".\n").length)

theorem variables_read (vs : Items) (h : plainVariables vs = true) (f : Nat) (k : List Nat)
    (hf : (variables vs).length < f) :
    readVariables f (variables vs ++ (t!"Require " ++ k)) = some (vs, k) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  match vs with
  | .nil => simp [variables, readVariables, strip_append]
  | .cons (.list (.cons (.word n) xs)) vs =>
    simp only [plainVariables, Bool.and_eq_true] at h
    simp only [variables, List.length_append] at hf
    have hl : (t!"Let $").length = 5 := rfl
    have h1 := name_read h.1.1 (k := t!" be a subset of " ++ (axes true xs ++ (variables vs ++
      (t!"Require " ++ k)))) (by rintro c r ⟨⟩; rfl)
    have h2 := axes_read true xs h.1.2 f (variables vs ++ (t!"Require " ++ k)) (by omega)
    have h3 := variables_read vs h.2 f k (by omega)
    have h4 := strip_apart (a := t!"Require ") (b := t!"Let $") rfl
    simp only [variables, List.append_assoc, readVariables, h4]
    simp [strip_append, h1.1, h1.2, h2, h3]
  | .cons (.word _) _ | .cons (.int _) _ | .cons (.bool _) _ | .cons (.object _) _
  | .cons (.list .nil) _ | .cons (.list (.cons (.int _) _)) _ | .cons (.list (.cons (.bool _) _)) _
  | .cons (.list (.cons (.list _) _)) _ | .cons (.list (.cons (.object _) _)) _ =>
    simp [plainVariables] at h

theorem variables_head (vs : Items) (k : List Nat) :
    strip t!"Universe " (variables vs ++ (t!"Require " ++ k)) = none := by
  match vs with
  | .cons (.list (.cons (.word n) xs)) vs => simp only [variables, List.append_assoc]; rfl
  | .nil | .cons (.word _) _ | .cons (.int _) _ | .cons (.bool _) _ | .cons (.object _) _
  | .cons (.list .nil) _ | .cons (.list (.cons (.int _) _)) _ | .cons (.list (.cons (.bool _) _)) _
  | .cons (.list (.cons (.list _) _)) _ | .cons (.list (.cons (.object _) _)) _ => rfl

theorem sets_read (us : Fields) (vs : Items) (hu : plainUniverses us = true)
    (hv : plainVariables vs = true) (f : Nat) (k : List Nat)
    (hf : (universes us).length + (variables vs).length + 1 < f) :
    readSets f (universes us ++ (variables vs ++ (t!"Require " ++ k))) = some (us, vs, k) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  match us with
  | .nil =>
    simp only [universes, List.nil_append, readSets, variables_head]
    simp [variables_read vs hv f k (by omega)]
  | .cons n d us =>
    simp only [plainUniverses, Bool.and_eq_true] at hu
    simp only [universes, List.length_append] at hf
    have hl : (t!"Universe ").length = 9 := rfl
    have h1 := name_read hu.1 (k := t!" is " ++ (Json.write true d ++ (t!".\n" ++ (universes us ++
      (variables vs ++ (t!"Require " ++ k)))))) (by rintro c r ⟨⟩; rfl)
    have h2 := Json.value_write true d f (t!".\n" ++ (universes us ++
      (variables vs ++ (t!"Require " ++ k)))) (by omega) (show ¬ (48 ≤ 46 ∧ 46 ≤ 57) by decide)
    have h3 := sets_read us vs hu.2 hv f k (by omega)
    simp only [universes, List.append_assoc, readSets]
    simp [strip_append, h1.1, h1.2, h2, h3]

theorem scope_read (o : Scope) (rule : Data) (h : plainScope o rule = true) (f : Nat)
    (k : List Nat) (hf : (lines o rule).length < f) :
    readScope f (lines o rule ++ (t!"Require " ++ k)) = some (o, k) := by
  match o with
  | .named ds =>
    simp only [lines, List.length_append] at hf
    have := domains_read ds h f k (by omega)
    simp [lines, readScope, strip_append, this]
  | .integers ns =>
    simp only [lines, List.length_append] at hf
    have := names_read (kind := w!" be any integer.\n") ⟨_, rfl⟩ ns h f k (by omega)
    have h1 := strip_apart (a := t!"Choose a named assignment.\n")
      (b := t!"Choose an integer assignment.\n") rfl
    simp [lines, readScope, h1, strip_append, this]
  | .booleans ns =>
    simp only [lines, List.length_append] at hf
    have := names_read (kind := w!" be a bit.\n") ⟨_, rfl⟩ ns h f k (by omega)
    have h1 := strip_apart (a := t!"Choose a named assignment.\n")
      (b := t!"Choose a Boolean assignment.\n") rfl
    have h2 := strip_apart (a := t!"Choose an integer assignment.\n")
      (b := t!"Choose a Boolean assignment.\n") rfl
    simp [lines, readScope, h1, h2, strip_append, this]
  | .sets us vs =>
    simp only [plainScope, Bool.and_eq_true] at h
    simp only [lines, List.length_append] at hf
    have hl : (t!"Choose sets and relations.\n").length = 27 := rfl
    have := sets_read us vs h.1 h.2 f k (by omega)
    have h1 := strip_apart (a := t!"Choose a named assignment.\n")
      (b := t!"Choose sets and relations.\n") rfl
    have h2 := strip_apart (a := t!"Choose an integer assignment.\n")
      (b := t!"Choose sets and relations.\n") rfl
    have h3 := strip_apart (a := t!"Choose a Boolean assignment.\n")
      (b := t!"Choose sets and relations.\n") rfl
    simp [lines, readScope, h1, h2, h3, strip_append, this]
  | .integer =>
    have h1 := strip_apart (a := t!"Choose a named assignment.\n")
      (b := t!"Let $x be any integer.\n") rfl
    have h2 := strip_apart (a := t!"Choose an integer assignment.\n")
      (b := t!"Let $x be any integer.\n") rfl
    have h3 := strip_apart (a := t!"Choose a Boolean assignment.\n")
      (b := t!"Let $x be any integer.\n") rfl
    have h4 := strip_apart (a := t!"Choose sets and relations.\n")
      (b := t!"Let $x be any integer.\n") rfl
    simp [lines, readScope, h1, h2, h3, h4, strip_append]
  | .ratio =>
    have h1 := strip_apart (a := t!"Choose a named assignment.\n") (b := t!"Let $x be any rational number. An equation with an undefined quotient is false.\n") rfl
    have h2 := strip_apart (a := t!"Choose an integer assignment.\n") (b := t!"Let $x be any rational number. An equation with an undefined quotient is false.\n") rfl
    have h3 := strip_apart (a := t!"Choose a Boolean assignment.\n") (b := t!"Let $x be any rational number. An equation with an undefined quotient is false.\n") rfl
    have h4 := strip_apart (a := t!"Choose sets and relations.\n") (b := t!"Let $x be any rational number. An equation with an undefined quotient is false.\n") rfl
    have h5 := strip_apart (a := t!"Let $x be any integer.\n") (b := t!"Let $x be any rational number. An equation with an undefined quotient is false.\n") rfl
    simp [lines, readScope, h1, h2, h3, h4, h5, strip_append]
  | .result =>
    simp only [plainScope, Option.isSome_iff_exists] at h
    obtain ⟨t, ht⟩ := h
    obtain ⟨h7, ha⟩ := line_checked ht
    simp only [apartAll, Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩ := ha
    simp only [lines, opening, ht, Option.getD_some, List.append_assoc, List.cons_append,
      List.nil_append, readScope, strip_apart h1, strip_apart h2, strip_apart h3, strip_apart h4,
      strip_apart h5, strip_apart h6, strip_apart h8, skip_line h7]
    simp [strip_append]
  | .observe o =>
    simp only [plainScope] at h
    simp only [lines, List.length_append] at hf
    have h1 := strip_apart (a := t!"Choose a named assignment.\n") (b := t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n") rfl
    have h2 := strip_apart (a := t!"Choose an integer assignment.\n") (b := t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n") rfl
    have h3 := strip_apart (a := t!"Choose a Boolean assignment.\n") (b := t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n") rfl
    have h4 := strip_apart (a := t!"Choose sets and relations.\n") (b := t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n") rfl
    have h5 := strip_apart (a := t!"Let $x be any integer.\n") (b := t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n") rfl
    have h6 := strip_apart (a := t!"Let $x be any rational number. An equation with an undefined \
      quotient is false.\n") (b := t!"Choose $x as the observed value at any rational assignment of the other variables. \
    An equation with an undefined quotient is false.\n") rfl
    have hk : End (t!".\n" ++ (t!"Require " ++ k)) := ⟨rfl, by decide⟩
    have he := term_expr o f _ h (by omega) hk
    simp [lines, readScope, readObserved, h1, h2, h3, h4, h5, h6, strip_append, he]

theorem request_read (a : Request) (h : plainRequest a = true) (f : Nat) (hf : (request a).length ≤ f) :
    readRequest f (request a) = some a := by
  have hm : ∀ (c : Data) (t : Nat), plain c = true → (expr c).length ≤ f →
      (∃ r, Word.bytes t = 32 :: r) → term f (expr c ++ Word.bytes t) = some (c, Word.bytes t) := by
    rintro c t h hf ⟨r, hr⟩
    exact term_expr c f _ h hf (by rw [hr]; exact ⟨rfl, by decide⟩)
  match a with
  | .one => rfl
  | .unique => rfl
  | .all => rfl
  | .count => rfl
  | .classify => rfl
  | .min c =>
    simp only [request, List.length_append] at hf
    have := hm c w!" over the solutions." h (by omega) ⟨_, rfl⟩
    have h1 := append_ne (a := t!"Find one solution.") (b := t!"Minimize ") rfl
    have h2 := append_ne (a := t!"Find the unique solution.") (b := t!"Minimize ") rfl
    have h3 := append_ne (a := t!"Find every solution.") (b := t!"Minimize ") rfl
    have h4 := append_ne (a := t!"Count the solutions.") (b := t!"Minimize ") rfl
    have h5 := append_ne (a := t!"Classify the solution set.") (b := t!"Minimize ") rfl
    simp [request, readRequest, h1, h2, h3, h4, h5, strip_append, this]
  | .max c =>
    simp only [request, List.length_append] at hf
    have := hm c w!" over the solutions." h (by omega) ⟨_, rfl⟩
    have h1 := append_ne (a := t!"Find one solution.") (b := t!"Maximize ") rfl
    have h2 := append_ne (a := t!"Find the unique solution.") (b := t!"Maximize ") rfl
    have h3 := append_ne (a := t!"Find every solution.") (b := t!"Maximize ") rfl
    have h4 := append_ne (a := t!"Count the solutions.") (b := t!"Maximize ") rfl
    have h5 := append_ne (a := t!"Classify the solution set.") (b := t!"Maximize ") rfl
    have h6 := strip_apart (a := t!"Minimize ") (b := t!"Maximize ") rfl
    simp [request, readRequest, h1, h2, h3, h4, h5, h6, strip_append, this]
  | .prove c =>
    simp only [request, List.length_append] at hf
    have := hm c w!" for every solution." h (by omega) ⟨_, rfl⟩
    have h1 := append_ne (a := t!"Find one solution.") (b := t!"Prove ") rfl
    have h2 := append_ne (a := t!"Find the unique solution.") (b := t!"Prove ") rfl
    have h3 := append_ne (a := t!"Find every solution.") (b := t!"Prove ") rfl
    have h4 := append_ne (a := t!"Count the solutions.") (b := t!"Prove ") rfl
    have h5 := append_ne (a := t!"Classify the solution set.") (b := t!"Prove ") rfl
    have h6 := strip_apart (a := t!"Minimize ") (b := t!"Prove ") rfl
    have h7 := strip_apart (a := t!"Maximize ") (b := t!"Prove ") rfl
    simp [request, readRequest, h1, h2, h3, h4, h5, h6, h7, strip_append, this]

/-- A written statement is read back as its question. -/
theorem parse_write (q : Statement) (h : plainStatement q = true) : parse (write q) = some q := by
  simp only [plainStatement, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hl : (t!"Require ").length = 8 := rfl
  have h1 := scope_read q.scope q.rule h1 (write q).length
    (expr q.rule ++ (t!".\n" ++ request q.request)) (by simp only [write, List.length_append]; omega)
  have h2 := term_expr q.rule (write q).length (t!".\n" ++ request q.request) h2
    (by simp only [write, List.length_append]; omega) ⟨rfl, by decide⟩
  have h3 := request_read q.request h3 (write q).length
    (by simp only [write, List.length_append]; omega)
  rw [parse]
  generalize (write q).length = f at *
  simp [write, h1, h2, strip_append, h3]

theorem read_write (q : Statement) (h : plainStatement q = true) (s : String)
    (hs : codes s = write q) : read s = some q := by simp [read, hs, parse_write q h]

/-- Whatever is read is the statement of what was understood. -/
theorem write_read {s : String} {q : Statement} (h : read s = some q) : write q = codes s := by
  unfold read at h
  split at h
  · split at h <;> simp_all
  · simp at h
end Problema.Wording

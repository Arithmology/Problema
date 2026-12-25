import Problema.WordingProof
/-!
Writers for the kernel. They build the letters of a text from the back, straight
on recursors, which the kernel evaluates several times faster than the equations
in `Problema.Text` and `Problema.Wording`. Each is proved to give the same text,
so nothing here has to be read to know what a statement means.
-/

namespace Problema.Print

/-- The letters of a word before `k`. -/
noncomputable def spell (w : Nat) (k : List Char) : List Char :=
  Nat.rec (motive := fun _ => Nat → List Char) (fun _ => k)
    (fun _ ih w => cond (Nat.beq w 0) k (Char.ofNat (Nat.mod w 256) :: ih (Nat.div w 256))) w w

def chars (l : List Nat) : List Char := l.map Char.ofNat

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

theorem spell_eq (w : Nat) (k : List Char) : spell w k = chars (Word.bytes w) ++ k := by
  have : ∀ n v, v ≤ n → (Nat.rec (motive := fun _ => Nat → List Char) (fun _ => k)
      (fun _ ih w => cond (Nat.beq w 0) k (Char.ofNat (Nat.mod w 256) :: ih (Nat.div w 256))) n v :
      List Char) = chars (Word.bytes v) ++ k := by
    intro n
    induction n with
    | zero => intro v hv; obtain rfl : v = 0 := by omega
              rfl
    | succ n ih =>
      intro v hv
      by_cases h : v = 0
      · subst h; rfl
      · have hb := beq_false h
        rw [Word.bytes_eq, ite_eq_right h]
        simp only [hb, Bool.cond_false]
        exact congrArg (Char.ofNat (v % 256) :: ·) (ih (v / 256) (by omega))
  exact this w w (Nat.le_refl _)

/-- The letters of a word inside quotation marks. -/
noncomputable def escaped (w : Nat) (k : List Char) : List Char :=
  Nat.rec (motive := fun _ => Nat → List Char) (fun _ => k)
    (fun _ ih w => cond (Nat.beq w 0) k
      (cond (cond (Nat.beq (Nat.mod w 256) 34) true (Nat.beq (Nat.mod w 256) 92))
        (Char.ofNat 92 :: Char.ofNat (Nat.mod w 256) :: ih (Nat.div w 256))
        (Char.ofNat (Nat.mod w 256) :: ih (Nat.div w 256)))) w w

theorem escaped_eq (w : Nat) (k : List Char) :
    escaped w k = chars (Json.escape (Word.bytes w)) ++ k := by
  have : ∀ n v, v ≤ n → (Nat.rec (motive := fun _ => Nat → List Char) (fun _ => k)
      (fun _ ih w => cond (Nat.beq w 0) k
        (cond (cond (Nat.beq (Nat.mod w 256) 34) true (Nat.beq (Nat.mod w 256) 92))
          (Char.ofNat 92 :: Char.ofNat (Nat.mod w 256) :: ih (Nat.div w 256))
          (Char.ofNat (Nat.mod w 256) :: ih (Nat.div w 256)))) n v :
      List Char) = chars (Json.escape (Word.bytes v)) ++ k := by
    intro n
    induction n with
    | zero => intro v hv; obtain rfl : v = 0 := by omega
              rfl
    | succ n ih =>
      intro v hv
      by_cases h : v = 0
      · subst h; rfl
      · have hb := beq_false h
        have ih := ih (v / 256) (by omega)
        rw [Word.bytes_eq, ite_eq_right h, Json.escape]
        simp only [hb, Bool.cond_false]
        by_cases h1 : v % 256 = 34 ∨ v % 256 = 92
        · rw [ite_eq_left h1]
          have : cond (Nat.beq (Nat.mod v 256) 34) true (Nat.beq (Nat.mod v 256) 92) = true := by
            rcases h1 with h1 | h1 <;> simp [show Nat.mod v 256 = v % 256 from rfl, h1]
          rw [this]
          exact congrArg (Char.ofNat 92 :: Char.ofNat (v % 256) :: ·) ih
        · rw [ite_eq_right h1]
          have : cond (Nat.beq (Nat.mod v 256) 34) true (Nat.beq (Nat.mod v 256) 92) = false := by
            simp only [not_or] at h1
            rw [show Nat.mod v 256 = v % 256 from rfl, beq_false h1.1, beq_false h1.2]
            rfl
          rw [this]
          exact congrArg (Char.ofNat (v % 256) :: ·) ih
  exact this w w (Nat.le_refl _)

/-- The digits of a number before `k`. -/
noncomputable def digits (n : Nat) (k : List Char) : List Char :=
  Nat.rec (motive := fun _ => Nat → List Char → List Char) (fun _ k => k)
    (fun _ ih n k => cond (Nat.ble 10 n)
      (ih (Nat.div n 10) (Char.ofNat (Nat.add 48 (Nat.mod n 10)) :: k))
      (Char.ofNat (Nat.add 48 n) :: k)) (Nat.succ n) n k

theorem digits_eq (n : Nat) (k : List Char) : digits n k = chars (Json.digits n) ++ k := by
  have : ∀ m n k, n < m → (Nat.rec (motive := fun _ => Nat → List Char → List Char) (fun _ k => k)
      (fun _ ih n k => cond (Nat.ble 10 n)
        (ih (Nat.div n 10) (Char.ofNat (Nat.add 48 (Nat.mod n 10)) :: k))
        (Char.ofNat (Nat.add 48 n) :: k)) m n k : List Char) = chars (Json.digits n) ++ k := by
    intro m
    induction m with
    | zero => intro n k h; omega
    | succ m ih =>
      intro n k h
      rw [Json.digits]
      by_cases hn : n < 10
      · have hb := ble_false hn
        simp only [hb, Bool.cond_false, ite_eq_left hn]
        rfl
      · have hb : Nat.ble 10 n = true := by rw [Nat.ble_eq]; omega
        simp only [hb, Bool.cond_true, ite_eq_right hn]
        have := ih (n / 10) (Char.ofNat (48 + n % 10) :: k) (by omega)
        refine Eq.trans this ?_
        simp [chars]
  exact this (n + 1) n k (by omega)

noncomputable def quote (w : Nat) (k : List Char) : List Char :=
  Char.ofNat 34 :: escaped w (Char.ofNat 34 :: k)

theorem quote_eq (w : Nat) (k : List Char) : quote w k = chars (Json.quote w) ++ k := by
  simp [quote, escaped_eq, Json.quote, chars]

noncomputable def number (i : Int) (k : List Char) : List Char :=
  Int.rec (fun n => digits n k) (fun n => Char.ofNat 45 :: digits (Nat.succ n) k) i

theorem number_eq (i : Int) (k : List Char) : number i k = chars (Json.number i) ++ k := by
  cases i with
  | ofNat n => exact digits_eq n k
  | negSucc n => exact congrArg (Char.ofNat 45 :: ·) (digits_eq (n + 1) k)

noncomputable def truth (b : Bool) (k : List Char) : List Char :=
  cond b (Char.ofNat 116 :: Char.ofNat 114 :: Char.ofNat 117 :: Char.ofNat 101 :: k)
    (Char.ofNat 102 :: Char.ofNat 97 :: Char.ofNat 108 :: Char.ofNat 115 :: Char.ofNat 101 :: k)

theorem truth_eq (b : Bool) (k : List Char) : truth b k = chars (Json.truth b) ++ k := by
  cases b <;> rfl

/-- A separator, with a space behind it in a statement, if something came before. -/
noncomputable def mark (gap first : Bool) (c : Nat) (k : List Char) : List Char :=
  cond first k (Char.ofNat c :: cond gap (Char.ofNat 32 :: k) k)

/-- Letters of an element that is not the first, or of the first one. -/
abbrev Rest := Bool → List Char → List Char

noncomputable def json (gap : Bool) (d : Data) : List Char → List Char :=
  Data.rec (motive_1 := fun _ => List Char → List Char) (motive_2 := fun _ => Rest)
    (motive_3 := fun _ => Rest) quote number truth
    (fun _ xs k => Char.ofNat 91 :: xs true k)
    (fun _ fs k => Char.ofNat 123 :: fs true k)
    (fun _ k => Char.ofNat 93 :: k)
    (fun _ _ x xs first k => mark gap first 44 (x (xs false k)))
    (fun _ k => Char.ofNat 125 :: k)
    (fun n _ _ x fs first k => mark gap first 44 (quote n (mark gap false 58 (x (fs false k))))) d

noncomputable def items (gap : Bool) (xs : Items) : Rest :=
  Items.rec (motive_1 := fun _ => List Char → List Char) (motive_2 := fun _ => Rest)
    (motive_3 := fun _ => Rest) quote number truth
    (fun _ xs k => Char.ofNat 91 :: xs true k)
    (fun _ fs k => Char.ofNat 123 :: fs true k)
    (fun _ k => Char.ofNat 93 :: k)
    (fun _ _ x xs first k => mark gap first 44 (x (xs false k)))
    (fun _ k => Char.ofNat 125 :: k)
    (fun n _ _ x fs first k => mark gap first 44 (quote n (mark gap false 58 (x (fs false k))))) xs

noncomputable def fields (gap : Bool) (fs : Fields) : Rest :=
  Fields.rec (motive_1 := fun _ => List Char → List Char) (motive_2 := fun _ => Rest)
    (motive_3 := fun _ => Rest) quote number truth
    (fun _ xs k => Char.ofNat 91 :: xs true k)
    (fun _ fs k => Char.ofNat 123 :: fs true k)
    (fun _ k => Char.ofNat 93 :: k)
    (fun _ _ x xs first k => mark gap first 44 (x (xs false k)))
    (fun _ k => Char.ofNat 125 :: k)
    (fun n _ _ x fs first k => mark gap first 44 (quote n (mark gap false 58 (x (fs false k))))) fs

theorem comma_eq (gap first : Bool) (k : List Char) :
    mark gap first 44 k = chars (if first then [] else Json.comma gap) ++ k := by
  cases gap <;> cases first <;> rfl
theorem colon_eq (gap : Bool) (k : List Char) :
    mark gap false 58 k = chars (Json.colon gap) ++ k := by cases gap <;> rfl

theorem chars_append (a b : List Nat) : chars (a ++ b) = chars a ++ chars b := List.map_append

mutual
theorem json_eq (gap : Bool) (d : Data) (k : List Char) :
    json gap d k = chars (Json.write gap d) ++ k := by
  match d with
  | .word w => rw [Json.write]; exact quote_eq w k
  | .int i => rw [Json.write]; exact number_eq i k
  | .bool b => rw [Json.write]; exact truth_eq b k
  | .list xs => rw [Json.write]; exact congrArg (Char.ofNat 91 :: ·) (items_eq gap true xs k)
  | .object fs => rw [Json.write]; exact congrArg (Char.ofNat 123 :: ·) (fields_eq gap true fs k)
theorem items_eq (gap first : Bool) (xs : Items) (k : List Char) :
    items gap xs first k = chars (Json.items gap first xs) ++ k := by
  match xs with
  | .nil => rw [Json.items]; rfl
  | .cons x xs =>
    rw [Json.items, chars_append, chars_append, List.append_assoc, List.append_assoc,
      ← items_eq gap false xs k, ← json_eq gap x, ← comma_eq]
    rfl
theorem fields_eq (gap first : Bool) (fs : Fields) (k : List Char) :
    fields gap fs first k = chars (Json.fields gap first fs) ++ k := by
  match fs with
  | .nil => rw [Json.fields]; rfl
  | .cons n x fs =>
    simp only [Json.fields, chars_append, List.append_assoc]
    rw [← fields_eq gap false fs k, ← json_eq gap x, ← colon_eq, ← quote_eq, ← comma_eq]
    rfl
end

/-- ASCII letters are their own bytes. -/
theorem codes_chars {l : List Nat} (h : ∀ c ∈ l, c < 128) : codes (String.ofList (chars l)) = l := by
  have one : ∀ c < 128, (String.utf8EncodeChar (Char.ofNat c)).map UInt8.toNat = [c] := by
    decide +kernel
  have : codes (String.ofList (chars l)) =
      ((chars l).flatMap String.utf8EncodeChar).map UInt8.toNat := rfl
  rw [this]
  clear this
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [chars, List.map_cons, List.flatMap_cons, List.map_append, one c (h c List.mem_cons_self)]
    exact congrArg (c :: ·) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- All bytes of a word are ASCII. One bit operation settles words of up to 64 letters. -/
def asciiWord (w : Nat) : Bool :=
  cond (Nat.beq (Nat.land w
    0x80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080) 0)
    (Nat.blt w
      0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) false

theorem asciiWord_bytes {w : Nat} (h : asciiWord w = true) : ∀ c ∈ Word.bytes w, c < 128 := by
  have hm : 128 * Wording.ones 64 =
      0x80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080 := by
    decide +kernel
  rw [asciiWord] at h
  cases h1 : Nat.beq (Nat.land w
    0x80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080) 0
  · rw [h1] at h; cases h
  · rw [h1] at h
    have h1 := Nat.eq_of_beq_eq_true h1
    rw [← hm] at h1
    exact Wording.low_bytes 64 (by simpa [Nat.blt_eq] using h) h1

def both (a b : Bool) : Bool := cond a b false

theorem both_eq {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by cases a <;> simp [both]

/-- Every word in some data is ASCII. -/
noncomputable def ascii (d : Data) : Bool :=
  Data.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    asciiWord (fun _ => true) (fun _ => true) (fun _ xs => xs) (fun _ fs => fs)
    true (fun _ _ x xs => both x xs) true (fun n _ _ x fs => both (asciiWord n) (both x fs)) d
noncomputable def asciiItems (xs : Items) : Bool :=
  Items.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    asciiWord (fun _ => true) (fun _ => true) (fun _ xs => xs) (fun _ fs => fs)
    true (fun _ _ x xs => both x xs) true (fun n _ _ x fs => both (asciiWord n) (both x fs)) xs
noncomputable def asciiFields (fs : Fields) : Bool :=
  Fields.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    asciiWord (fun _ => true) (fun _ => true) (fun _ xs => xs) (fun _ fs => fs)
    true (fun _ _ x xs => both x xs) true (fun n _ _ x fs => both (asciiWord n) (both x fs)) fs

/-- A text of ASCII letters. -/
def Low (l : List Nat) : Prop := ∀ c ∈ l, c < 128

theorem Low.append {a b : List Nat} (ha : Low a) (hb : Low b) : Low (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h
theorem Low.cons {c : Nat} {l : List Nat} (hc : c < 128) (h : Low l) : Low (c :: l) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact hc
  · exact h d hd
theorem Low.nil : Low [] := by intro c hc; cases hc

theorem low_digits (n : Nat) : Low (Json.digits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Json.digits]
    split
    · exact .cons (by omega) .nil
    · exact (ih (n / 10) (by omega)).append (.cons (by omega) .nil)

theorem low_number (i : Int) : Low (Json.number i) := by
  cases i with
  | ofNat n => exact low_digits n
  | negSucc n => exact .cons (by decide) (low_digits _)

theorem low_escape {l : List Nat} (h : Low l) : Low (Json.escape l) := by
  induction l with
  | nil => exact .nil
  | cons c l ih =>
    have hc := h c List.mem_cons_self
    have hl := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    rw [Json.escape]
    split
    · exact .cons (by decide) (.cons hc hl)
    · exact .cons hc hl

theorem low_quote {w : Nat} (h : asciiWord w = true) : Low (Json.quote w) :=
  .cons (by decide) ((low_escape (asciiWord_bytes h)).append (.cons (by decide) .nil))

theorem low_truth (b : Bool) : Low (Json.truth b) := by cases b <;> (unfold Low; decide)
theorem low_comma (gap : Bool) : Low (Json.comma gap) := by cases gap <;> (unfold Low; decide)
theorem low_colon (gap : Bool) : Low (Json.colon gap) := by cases gap <;> (unfold Low; decide)

theorem low_first (first : Bool) {l : List Nat} (h : Low l) : Low (if first then [] else l) := by
  cases first
  · exact h
  · exact .nil

mutual
theorem low_json (gap : Bool) (d : Data) (h : ascii d = true) : Low (Json.write gap d) := by
  match d with
  | .word w => rw [Json.write]; exact low_quote h
  | .int i => rw [Json.write]; exact low_number i
  | .bool b => rw [Json.write]; exact low_truth b
  | .list xs => rw [Json.write]; exact .cons (by decide) (low_items gap true xs h)
  | .object fs => rw [Json.write]; exact .cons (by decide) (low_fields gap true fs h)
theorem low_items (gap first : Bool) (xs : Items) (h : asciiItems xs = true) :
    Low (Json.items gap first xs) := by
  match xs with
  | .nil => rw [Json.items]; exact .cons (by decide) .nil
  | .cons x xs =>
    have ⟨h1, h2⟩ : ascii x = true ∧ asciiItems xs = true := both_eq.1 h
    rw [Json.items]
    exact ((low_first first (low_comma gap)).append (low_json gap x h1)).append
      (low_items gap false xs h2)
theorem low_fields (gap first : Bool) (fs : Fields) (h : asciiFields fs = true) :
    Low (Json.fields gap first fs) := by
  match fs with
  | .nil => rw [Json.fields]; exact .cons (by decide) .nil
  | .cons n x fs =>
    have ⟨h0, h12⟩ : asciiWord n = true ∧ both (ascii x) (asciiFields fs) = true := both_eq.1 h
    have ⟨h1, h2⟩ := both_eq.1 h12
    rw [Json.fields]
    exact ((((low_first first (low_comma gap)).append (low_quote h0)).append
      (low_colon gap)).append (low_json gap x h1)).append (low_fields gap false fs h2)
end

/-- Enough for the kernel to know what a JSON text says. -/
theorem read_json {s : String} {d : Data} (h : s = String.ofList (json false d []))
    (ha : ascii d = true) : Json.read s = some d := by
  refine Json.read_write d s ?_
  rw [h, json_eq, List.append_nil]
  exact codes_chars (low_json false d ha)

/-- `Wording.symbols.lookup`, with one comparison for most operators. -/
def symbol (f : Nat) : Option Nat :=
  cond (Nat.ble f 0xffffff)
    (cond (Nat.beq f w!"eq") (some w!" = ") <| cond (Nat.beq f w!"ne") (some w!" != ") <|
    cond (Nat.beq f w!"lt") (some w!" < ") <| cond (Nat.beq f w!"gt") (some w!" > ") <|
    cond (Nat.beq f w!"le") (some w!" <= ") <| cond (Nat.beq f w!"ge") (some w!" >= ") <|
    cond (Nat.beq f w!"add") (some w!" + ") <| cond (Nat.beq f w!"sub") (some w!" - ") <|
    cond (Nat.beq f w!"mul") (some w!" * ") <| cond (Nat.beq f w!"div") (some w!" / ") <|
    cond (Nat.beq f w!"mod") (some w!" mod ") <| cond (Nat.beq f w!"and") (some w!" and ") <|
    cond (Nat.beq f w!"or") (some w!" or ") none)
    (cond (Nat.beq f w!"implies") (some w!" implies ") none)

theorem symbol_eq (f : Nat) : symbol f = Wording.symbols.lookup f := by
  have hb : ∀ a, (f == a) = Nat.beq f a := fun _ => rfl
  simp only [Wording.symbols, List.lookup_cons, List.lookup_nil, hb]
  by_cases h : f ≤ 0xffffff
  · have h1 : Nat.ble f 0xffffff = true := by rw [Nat.ble_eq]; exact h
    have h2 : Nat.beq f w!"implies" = false := beq_false (by omega)
    simp only [symbol, h1, h2, Bool.cond_true]
    repeat' (split <;> simp_all only [Bool.cond_true, Bool.cond_false])
  · have h1 : Nat.ble f 0xffffff = false := ble_false (by omega)
    simp only [symbol, h1, Bool.cond_false]
    rw [beq_false (a := f) (b := w!"eq") (by omega), beq_false (a := f) (b := w!"ne") (by omega),
      beq_false (a := f) (b := w!"lt") (by omega), beq_false (a := f) (b := w!"gt") (by omega),
      beq_false (a := f) (b := w!"le") (by omega), beq_false (a := f) (b := w!"ge") (by omega),
      beq_false (a := f) (b := w!"add") (by omega), beq_false (a := f) (b := w!"sub") (by omega),
      beq_false (a := f) (b := w!"mul") (by omega), beq_false (a := f) (b := w!"div") (by omega),
      beq_false (a := f) (b := w!"mod") (by omega), beq_false (a := f) (b := w!"and") (by omega),
      beq_false (a := f) (b := w!"or") (by omega)]
    cases Nat.beq f w!"implies" <;> rfl

/-- How the elements of a list are written: as an operator with its arguments,
as the arguments of a table, or one after the other. -/
inductive Mode where
  | call
  | table
  | chain (sep close : Nat) (first : Bool)

/-- The name after `var`. -/
noncomputable def name : Items → List Char → List Char
  | .cons (.word v) .nil, k => Char.ofNat 36 :: spell v k
  | _, k => k

noncomputable def call (f : Nat) (xs : Items) (go : Mode → List Char → List Char)
    (k : List Char) : List Char :=
  cond (Nat.beq f w!"var") (name xs k) (cond (Nat.beq f w!"table") (go .table k)
    (Option.rec (spell f (Char.ofNat 40 :: go (.chain w!", " 41 true) k))
      (fun s => Char.ofNat 40 :: go (.chain s 41 true) k) (symbol f)))

/-- An element and the elements after it. The first flag of `x` asks for a list
of coordinates in square brackets. -/
noncomputable def element (x : Data) (xs : Items) (one : Bool → List Char → List Char)
    (go : Mode → List Char → List Char) (m : Mode) (k : List Char) : List Char :=
  match m with
  | .call =>
    match x with
    | .word f => call f xs go k
    | _ => k
  | .table =>
    match x, xs with
    | .list _, .cons rows .nil =>
      spell w!"allowed([" (one true (spell w!", " (json true rows (Char.ofNat 41 :: k))))
    | _, _ => k
  | .chain sep close first =>
    cond first (one false (go (.chain sep close false) k))
      (spell sep (one false (go (.chain sep close false) k)))

noncomputable def last (m : Mode) (k : List Char) : List Char :=
  match m with
  | .chain _ close _ => Char.ofNat close :: k
  | _ => k

noncomputable def expr (d : Data) : Bool → List Char → List Char :=
  Data.rec (motive_1 := fun _ => Bool → List Char → List Char)
    (motive_2 := fun _ => Mode → List Char → List Char) (motive_3 := fun _ => Unit)
    (fun w _ => quote w) (fun i _ => number i) (fun b _ => truth b)
    (fun _ xs names k => cond names (xs (.chain w!", " 93 true) k) (xs .call k))
    (fun _ _ _ k => k) last (fun x xs one go => element x xs one go) () (fun _ _ _ _ _ => ()) d

noncomputable def exprs (xs : Items) : Mode → List Char → List Char :=
  Items.rec (motive_1 := fun _ => Bool → List Char → List Char)
    (motive_2 := fun _ => Mode → List Char → List Char) (motive_3 := fun _ => Unit)
    (fun w _ => quote w) (fun i _ => number i) (fun b _ => truth b)
    (fun _ xs names k => cond names (xs (.chain w!", " 93 true) k) (xs .call k))
    (fun _ _ _ k => k) last (fun x xs one go => element x xs one go) () (fun _ _ _ _ _ => ()) xs

theorem name_eq (xs : Items) (k : List Char) : name xs k = chars (Wording.name xs) ++ k := by
  match xs with
  | .cons (.word v) .nil => exact congrArg (Char.ofNat 36 :: ·) (spell_eq v k)
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _
  | .cons (.word _) (.cons _ _) => rfl

mutual
theorem expr_eq (d : Data) (k : List Char) : expr d false k = chars (Wording.expr d) ++ k := by
  match d with
  | .word w => rw [Wording.expr]; exact quote_eq w k
  | .int i => rw [Wording.expr]; exact number_eq i k
  | .bool b => rw [Wording.expr]; exact truth_eq b k
  | .object fs => simp [Wording.expr, chars]; rfl
  | .list .nil => simp [Wording.expr, chars]; rfl
  | .list (.cons (.int _) _) | .list (.cons (.bool _) _) | .list (.cons (.list _) _)
  | .list (.cons (.object _) _) => simp [Wording.expr, chars]; rfl
  | .list (.cons (.word f) xs) =>
    have e : expr (.list (.cons (.word f) xs)) false k = call f xs (exprs xs) k := rfl
    rw [e, Wording.expr, call, symbol_eq]
    by_cases h1 : f = w!"var"
    · rw [ite_eq_left h1, h1]; exact name_eq xs k
    · rw [ite_eq_right h1, beq_false h1, Bool.cond_false]
      by_cases h2 : f = w!"table"
      · rw [ite_eq_left h2, h2]; exact table_eq xs k
      · rw [ite_eq_right h2, beq_false h2, Bool.cond_false]
        cases Wording.symbols.lookup f with
        | none =>
          simp only [chars_append, List.append_assoc]
          rw [spell_eq]
          exact congrArg (chars (Word.bytes f) ++ ·)
            (congrArg (Char.ofNat 40 :: ·) (chain_eq w!", " 41 true xs k))
        | some s => exact congrArg (Char.ofNat 40 :: ·) (chain_eq s 41 true xs k)
theorem table_eq (xs : Items) (k : List Char) :
    exprs xs .table k = chars (Wording.table xs) ++ k := by
  match xs with
  | .cons (.list ns) (.cons rows .nil) =>
    simp only [Wording.table, chars_append, List.append_assoc]
    have e : exprs (.cons (.list ns) (.cons rows .nil)) .table k = spell w!"allowed(["
      (exprs ns (.chain w!", " 93 true) (spell w!", " (json true rows (Char.ofNat 41 :: k)))) := rfl
    rw [e, spell_eq, chain_eq, spell_eq, json_eq]
    rfl
  | .nil => rfl
  | .cons (.word _) _ | .cons (.int _) _ | .cons (.bool _) _ | .cons (.object _) _ => rfl
  | .cons (.list _) .nil => rfl
  | .cons (.list _) (.cons _ (.cons _ _)) => rfl
theorem chain_eq (sep close : Nat) (first : Bool) (xs : Items) (k : List Char) :
    exprs xs (.chain sep close first) k = chars (Wording.chain sep close first xs) ++ k := by
  match xs with
  | .nil => rw [Wording.chain]; rfl
  | .cons x xs =>
    rw [Wording.chain, chars_append, chars_append, List.append_assoc, List.append_assoc,
      ← chain_eq sep close false xs k, ← expr_eq x]
    cases first
    · exact spell_eq sep _
    · rfl
end

noncomputable def find (f : Nat) (l : List (Nat × Nat)) : Option Nat :=
  List.rec none (fun o _ ih => cond (Nat.beq f o.1) (some o.2) ih) l

theorem find_eq (f : Nat) (l : List (Nat × Nat)) : find f l = l.lookup f := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.lookup_cons, ← ih]
    have : (f == o.1) = Nat.beq f o.1 := rfl
    rw [this]
    cases h : Nat.beq f o.1 <;> simp [find, h]

def head : Data → Nat
  | .list (.cons (.word f) _) => f
  | _ => 0

theorem head_eq (d : Data) : head d = Wording.head d := by
  match d with
  | .list (.cons (.word _) _) | .word _ | .int _ | .bool _ | .object _ | .list .nil
  | .list (.cons (.int _) _) | .list (.cons (.bool _) _) | .list (.cons (.list _) _)
  | .list (.cons (.object _) _) => rfl

noncomputable def line (rule : Data) : Option Nat :=
  cond (Wording.listed rule) (some Wording.design) (find (head rule) Wording.openings)

theorem line_eq (rule : Data) : line rule = Wording.line rule := by
  rw [line, find_eq, head_eq, Wording.line]

noncomputable def opening (rule : Data) : Nat :=
  Option.rec 0 (fun t => t) (line rule)

theorem opening_eq (rule : Data) : opening rule = Wording.opening rule := by
  rw [opening, line_eq, Wording.opening]
  cases Wording.line rule <;> rfl

noncomputable def endpoint (d : Data) (k : List Char) : List Char :=
  match d with
  | .int i => number i k
  | .word w => spell w k
  | _ => k

noncomputable def values (d : Data) (k : List Char) : List Char :=
  match d with
  | .object (.cons _ (.list (.cons a (.cons b _))) _) =>
    endpoint a (Char.ofNat 46 :: Char.ofNat 46 :: endpoint b k)
  | d => json true d k

noncomputable def domains (ds : Fields) (k : List Char) : List Char :=
  Fields.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Unit)
    (motive_3 := fun _ => List Char) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) () (fun _ _ _ _ => ()) k
    (fun n d _ _ ds => spell w!"Let $" (spell n (spell w!" range over "
      (values d (Char.ofNat 46 :: Char.ofNat 10 :: ds))))) ds

noncomputable def names (kind : Nat) (ns : Items) (k : List Char) : List Char :=
  Items.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => List Char)
    (motive_3 := fun _ => Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) k
    (fun x _ _ ns => match x with
      | .word n => spell w!"Let $" (spell n (spell kind ns))
      | _ => k) () (fun _ _ _ _ _ => ()) ns

noncomputable def universes (us : Fields) (k : List Char) : List Char :=
  Fields.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Unit)
    (motive_3 := fun _ => List Char) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) () (fun _ _ _ _ => ()) k
    (fun n d _ _ us => spell w!"Universe " (spell n (spell w!" is "
      (json true d (Char.ofNat 46 :: Char.ofNat 10 :: us))))) us

noncomputable def axes (ns : Items) (first : Bool) (k : List Char) : List Char :=
  Items.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Bool → List Char)
    (motive_3 := fun _ => Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) (fun _ => Char.ofNat 46 :: Char.ofNat 10 :: k)
    (fun x _ _ ns first => match x with
      | .word n => cond first (spell n (ns false)) (spell w!" times " (spell n (ns false)))
      | _ => Char.ofNat 46 :: Char.ofNat 10 :: k) () (fun _ _ _ _ _ => ()) ns first

noncomputable def variables (vs : Items) (k : List Char) : List Char :=
  Items.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => List Char)
    (motive_3 := fun _ => Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) k
    (fun x _ _ vs => match x with
      | .list (.cons (.word n) xs) =>
        spell w!"Let $" (spell n (spell w!" be a subset of " (axes xs true vs)))
      | _ => k) () (fun _ _ _ _ _ => ()) vs

noncomputable def lines (o : Scope) (rule : Data) (k : List Char) : List Char :=
  match o with
  | .integer => spell w!"Let $x be any integer.\n" k
  | .ratio =>
    spell w!"Let $x be any rational number. An equation with an undefined quotient is false.\n" k
  | .observe o =>
    spell w!"Choose $x as the observed value at any rational assignment of the other variables. \
      An equation with an undefined quotient is false.\n"
      (spell w!"Observe $x = " (expr o false (spell w!".\n" k)))
  | .result => spell (opening rule) (Char.ofNat 10 :: k)
  | .named ds => spell w!"Choose a named assignment.\n" (domains ds k)
  | .integers ns =>
    spell w!"Choose an integer assignment.\n" (names w!" be any integer.\n" ns k)
  | .booleans ns => spell w!"Choose a Boolean assignment.\n" (names w!" be a bit.\n" ns k)
  | .sets us vs => spell w!"Choose sets and relations.\n" (universes us (variables vs k))

noncomputable def request (r : Request) : List Char :=
  match r with
  | .one => spell w!"Find one solution." []
  | .unique => spell w!"Find the unique solution." []
  | .all => spell w!"Find every solution." []
  | .count => spell w!"Count the solutions." []
  | .classify => spell w!"Classify the solution set." []
  | .min c => spell w!"Minimize " (expr c false (spell w!" over the solutions." []))
  | .max c => spell w!"Maximize " (expr c false (spell w!" over the solutions." []))
  | .prove c => spell w!"Prove " (expr c false (spell w!" for every solution." []))

/-- The statement of a question. -/
noncomputable def statement (q : Statement) : List Char :=
  lines q.scope q.rule (spell w!"Require " (expr q.rule false
    (Char.ofNat 46 :: Char.ofNat 10 :: request q.request)))

theorem endpoint_eq (d : Data) (k : List Char) :
    endpoint d k = chars (Wording.endpoint d) ++ k := by
  match d with
  | .int i => exact number_eq i k
  | .word w => exact spell_eq w k
  | .bool _ | .list _ | .object _ => rfl

theorem stop_eq (k : List Char) :
    (Char.ofNat 46 :: Char.ofNat 10 :: k) = chars t!".\n" ++ k := rfl

theorem values_eq (d : Data) (k : List Char) : values d k = chars (Wording.values d) ++ k := by
  match d with
  | .object (.cons _ (.list (.cons a (.cons b _))) _) =>
    simp only [values, Wording.values, chars_append, List.append_assoc]
    rw [endpoint_eq a, endpoint_eq b]
    rfl
  | .word w => exact json_eq true (.word w) k
  | .int i => exact json_eq true (.int i) k
  | .bool b => exact json_eq true (.bool b) k
  | .list xs => exact json_eq true (.list xs) k
  | .object .nil => exact json_eq true (.object .nil) k
  | .object (.cons n (.word w) fs) => exact json_eq true (.object (.cons n (.word w) fs)) k
  | .object (.cons n (.int w) fs) => exact json_eq true (.object (.cons n (.int w) fs)) k
  | .object (.cons n (.bool w) fs) => exact json_eq true (.object (.cons n (.bool w) fs)) k
  | .object (.cons n (.object w) fs) => exact json_eq true (.object (.cons n (.object w) fs)) k
  | .object (.cons n (.list .nil) fs) => exact json_eq true (.object (.cons n (.list .nil) fs)) k
  | .object (.cons n (.list (.cons a .nil)) fs) =>
    exact json_eq true (.object (.cons n (.list (.cons a .nil)) fs)) k

theorem domains_eq (ds : Fields) (k : List Char) :
    domains ds k = chars (Wording.domains ds) ++ k := by
  match ds with
  | .nil => rfl
  | .cons n d ds =>
    simp only [Wording.domains, chars_append, List.append_assoc]
    rw [← domains_eq ds k, ← stop_eq, ← values_eq, ← spell_eq, ← spell_eq, ← spell_eq]
    rfl

theorem names_eq (kind : Nat) (ns : Items) (k : List Char) :
    names kind ns k = chars (Wording.names kind ns) ++ k := by
  match ns with
  | .cons (.word n) ns =>
    simp only [Wording.names, chars_append, List.append_assoc]
    rw [← names_eq kind ns k, ← spell_eq, ← spell_eq, ← spell_eq]
    rfl
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ => rfl

theorem universes_eq (us : Fields) (k : List Char) :
    universes us k = chars (Wording.universes us) ++ k := by
  match us with
  | .nil => rfl
  | .cons n d us =>
    simp only [Wording.universes, chars_append, List.append_assoc]
    rw [← universes_eq us k, ← stop_eq, ← json_eq, ← spell_eq, ← spell_eq, ← spell_eq]
    rfl

theorem axes_eq (first : Bool) (ns : Items) (k : List Char) :
    axes ns first k = chars (Wording.axes first ns) ++ k := by
  match ns with
  | .cons (.word n) ns =>
    simp only [Wording.axes, chars_append, List.append_assoc]
    rw [← axes_eq false ns k, ← spell_eq]
    cases first
    · exact spell_eq w!" times " _
    · rfl
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ => rfl

theorem variables_eq (vs : Items) (k : List Char) :
    variables vs k = chars (Wording.variables vs) ++ k := by
  match vs with
  | .cons (.list (.cons (.word n) xs)) vs =>
    simp only [Wording.variables, chars_append, List.append_assoc]
    rw [← variables_eq vs k, ← axes_eq, ← spell_eq, ← spell_eq, ← spell_eq]
    rfl
  | .nil | .cons (.word _) _ | .cons (.int _) _ | .cons (.bool _) _ | .cons (.object _) _
  | .cons (.list .nil) _ | .cons (.list (.cons (.int _) _)) _ | .cons (.list (.cons (.bool _) _)) _
  | .cons (.list (.cons (.list _) _)) _ | .cons (.list (.cons (.object _) _)) _ => rfl

theorem lines_eq (o : Scope) (rule : Data) (k : List Char) :
    lines o rule k = chars (Wording.lines o rule) ++ k := by
  match o with
  | .integer => simp only [lines, Wording.lines, spell_eq]
  | .ratio => simp only [lines, Wording.lines, spell_eq]
  | .observe o =>
    simp only [lines, Wording.lines, chars_append, List.append_assoc, spell_eq, expr_eq]
  | .result =>
    simp only [lines, Wording.lines, chars_append, List.append_assoc, spell_eq, opening_eq]
    rfl
  | .named ds => simp only [lines, Wording.lines, chars_append, List.append_assoc, spell_eq, domains_eq]
  | .integers ns => simp only [lines, Wording.lines, chars_append, List.append_assoc, spell_eq, names_eq]
  | .booleans ns => simp only [lines, Wording.lines, chars_append, List.append_assoc, spell_eq, names_eq]
  | .sets us vs =>
    simp only [lines, Wording.lines, chars_append, List.append_assoc, spell_eq, universes_eq,
      variables_eq]

theorem request_eq (r : Request) : request r = chars (Wording.request r) := by
  cases r <;>
    simp only [request, Wording.request, chars_append, spell_eq, expr_eq, List.append_nil]

theorem statement_eq (q : Statement) : statement q = chars (Wording.write q) := by
  simp only [statement, Wording.write, chars_append, lines_eq, spell_eq, expr_eq, request_eq]
  rfl

/-- Every byte of a word has a property. -/
noncomputable def every (p : Nat → Bool) (w : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih w => cond (Nat.beq w 0) true (cond (p (Nat.mod w 256)) (ih (Nat.div w 256)) false)) w w

theorem every_eq (p : Nat → Bool) (w : Nat) : every p w = (Word.bytes w).all p := by
  have : ∀ n v, v ≤ n → (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun _ ih w => cond (Nat.beq w 0) true
        (cond (p (Nat.mod w 256)) (ih (Nat.div w 256)) false)) n v : Bool) =
      (Word.bytes v).all p := by
    intro n
    induction n with
    | zero => intro v hv; obtain rfl : v = 0 := by omega
              rfl
    | succ n ih =>
      intro v hv
      by_cases h : v = 0
      · subst h; rfl
      · have ih := ih (v / 256) (by omega)
        rw [Word.bytes_eq, ite_eq_right h, List.all_cons]
        simp only [beq_false h, Bool.cond_false]
        rw [← ih]
        show cond (p (v % 256)) _ false = _
        cases p (v % 256) <;> rfl
  exact this w w (Nat.le_refl _)

/-- English letters, digits and the underscore, as a set of bits. -/
def plainLetter (c : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight 0x07fffffe87fffffe03ff000000000000 c) 1) 1
def smallLetter (c : Nat) : Bool := cond (Nat.ble 97 c) (Nat.ble c 122) false

theorem plainLetter_eq : ∀ c, plainLetter c = true → Wording.letter c = true ∧ c < 128 := by
  intro c h
  by_cases hc : c < 128
  · exact ⟨(by decide +kernel : ∀ c < 128, plainLetter c = true → Wording.letter c = true) c hc h, hc⟩
  · exfalso
    have : Nat.shiftRight 0x07fffffe87fffffe03ff000000000000 c = 0 := by
      show 0x07fffffe87fffffe03ff000000000000 >>> c = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
      right
      exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 128 ≤ c))
    rw [plainLetter, this] at h
    cases h

theorem smallLetter_eq (c : Nat) (h : smallLetter c = true) : Wording.small c = true ∧ c < 128 := by
  rw [smallLetter] at h
  cases h1 : Nat.ble 97 c
  · rw [h1] at h; cases h
  · rw [h1] at h
    have h2 : Nat.ble c 122 = true := h
    refine ⟨by simp [Wording.small, h1, h2], ?_⟩
    rw [Nat.ble_eq] at h2
    omega

/-- A name or an operator in ASCII. -/
noncomputable def isName (w : Nat) : Bool := cond (Nat.beq w 0) false (every plainLetter w)
noncomputable def isOperator (w : Nat) : Bool :=
  cond (Nat.beq w 0) false (cond (Nat.beq w w!"allowed") false (every smallLetter w))

theorem isName_eq {w : Nat} (h : isName w = true) :
    Nat.beq w 0 = false ∧ Wording.all Wording.letter w = true ∧ Low (Word.bytes w) := by
  rw [isName] at h
  cases h0 : Nat.beq w 0
  · rw [h0, Bool.cond_false, every_eq, List.all_eq_true] at h
    refine ⟨rfl, ?_, fun c hc => (plainLetter_eq c (h c hc)).2⟩
    rw [Wording.all, List.all_eq_true]
    exact fun c hc => (plainLetter_eq c (h c hc)).1
  · rw [h0] at h; cases h

theorem isOperator_eq {w : Nat} (h : isOperator w = true) : Nat.beq w 0 = false ∧
    Nat.beq w w!"allowed" = false ∧ Wording.all Wording.small w = true ∧ Low (Word.bytes w) := by
  rw [isOperator] at h
  cases h0 : Nat.beq w 0
  · rw [h0, Bool.cond_false] at h
    cases h1 : Nat.beq w w!"allowed"
    · rw [h1, Bool.cond_false, every_eq, List.all_eq_true] at h
      refine ⟨rfl, rfl, ?_, fun c hc => (smallLetter_eq c (h c hc)).2⟩
      rw [Wording.all, List.all_eq_true]
      exact fun c hc => (smallLetter_eq c (h c hc)).1
    · rw [h1] at h; cases h
  · rw [h0] at h; cases h

noncomputable def nameCheck : Items → Bool
  | .cons (.word v) .nil => isName v
  | _ => false

noncomputable def callCheck (f : Nat) (xs : Items) (go : Mode → Bool) : Bool :=
  cond (Nat.beq f w!"var") (nameCheck xs) (cond (Nat.beq f w!"table") (go .table)
    (Option.rec (both (isOperator f) (go (.chain 0 0 false)))
      (fun _ => both (Wording.several xs) (go (.chain 0 0 false))) (symbol f)))

noncomputable def elementCheck (x : Data) (xs : Items) (one : Bool → Bool) (go : Mode → Bool)
    (m : Mode) : Bool :=
  match m with
  | .call =>
    match x with
    | .word f => callCheck f xs go
    | _ => false
  | .table =>
    match x, xs with
    | .list _, .cons rows .nil => both (one true) (ascii rows)
    | _, _ => false
  | .chain _ _ _ => both (one false) (go m)

def lastCheck (m : Mode) : Bool :=
  match m with
  | .chain _ _ _ => true
  | _ => false

/-- The conditions of `Wording.plain`, and ASCII letters throughout. -/
noncomputable def check (d : Data) : Bool → Bool :=
  Data.rec (motive_1 := fun _ => Bool → Bool)
    (motive_2 := fun _ => Mode → Bool) (motive_3 := fun _ => Unit)
    (fun w _ => asciiWord w) (fun _ _ => true) (fun _ _ => true)
    (fun _ xs names => cond names (xs (.chain 0 0 false)) (xs .call))
    (fun _ _ _ => false) lastCheck elementCheck () (fun _ _ _ _ _ => ()) d
noncomputable def checks (xs : Items) : Mode → Bool :=
  Items.rec (motive_1 := fun _ => Bool → Bool)
    (motive_2 := fun _ => Mode → Bool) (motive_3 := fun _ => Unit)
    (fun w _ => asciiWord w) (fun _ _ => true) (fun _ _ => true)
    (fun _ xs names => cond names (xs (.chain 0 0 false)) (xs .call))
    (fun _ _ _ => false) lastCheck elementCheck () (fun _ _ _ _ _ => ()) xs

/-- Letters between arguments and at their end are ASCII. -/
def LowMarks (sep close : Nat) : Prop := Low (Word.bytes sep) ∧ close < 128

theorem low_comma_round : LowMarks w!", " 41 := ⟨by unfold Low; decide, by decide⟩
theorem low_comma_square : LowMarks w!", " 93 := ⟨by unfold Low; decide, by decide⟩
theorem low_symbol {f s : Nat} (h : Wording.symbols.lookup f = some s) : LowMarks s 41 := by
  refine ⟨?_, by decide⟩
  have hm : ∀ (l : List (Nat × Nat)), l.lookup f = some s →
      l.all (fun o => (Word.bytes o.2).all fun c => decide (c < 128)) = true →
        Low (Word.bytes s) := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      rw [List.lookup_cons, List.all_cons, Bool.and_eq_true]
      split
      · rintro ⟨⟩ ⟨h, -⟩ c hc
        simpa using List.all_eq_true.1 h c hc
      · exact fun h1 h2 => ih h1 h2.2
  exact hm _ h (by decide)

theorem low_name {xs : Items} (h : nameCheck xs = true) :
    Wording.named xs = true ∧ Low (Wording.name xs) := by
  match xs with
  | .cons (.word v) .nil =>
    have := isName_eq h
    exact ⟨this.2.1, .cons (by decide) this.2.2⟩
  | .nil | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _
  | .cons (.word _) (.cons _ _) => cases h

mutual
theorem check_eq (d : Data) (h : check d false = true) :
    Wording.plain d = true ∧ Low (Wording.expr d) := by
  match d with
  | .word w => rw [Wording.plain, Wording.expr]; exact ⟨rfl, low_quote h⟩
  | .int i => rw [Wording.plain, Wording.expr]; exact ⟨rfl, low_number i⟩
  | .bool b => rw [Wording.plain, Wording.expr]; exact ⟨rfl, low_truth b⟩
  | .object _ | .list .nil | .list (.cons (.int _) _) | .list (.cons (.bool _) _)
  | .list (.cons (.list _) _) | .list (.cons (.object _) _) => cases h
  | .list (.cons (.word f) xs) =>
    have h : callCheck f xs (checks xs) = true := h
    rw [callCheck] at h
    rw [Wording.plain, Wording.expr]
    by_cases h1 : f = w!"var"
    · rw [h1] at h
      rw [ite_eq_left h1, ite_eq_left h1]
      exact low_name h
    · rw [beq_false h1, Bool.cond_false] at h
      rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : f = w!"table"
      · rw [h2] at h
        rw [ite_eq_left h2, ite_eq_left h2]
        exact table_check xs h
      · rw [beq_false h2, Bool.cond_false, symbol_eq] at h
        rw [ite_eq_right h2, ite_eq_right h2]
        cases hs : Wording.symbols.lookup f with
        | none =>
          rw [hs] at h
          have ⟨h3, h4⟩ := both_eq.1 h
          have ⟨h5, h6, h7, h8⟩ := isOperator_eq h3
          have ⟨h9, h10⟩ := chain_check 0 0 false xs h4
          exact ⟨by simp [h5, h6, h7, h9],
            h8.append (.cons (by decide) (h10 _ 41 true low_comma_round))⟩
        | some s =>
          rw [hs] at h
          have ⟨h3, h4⟩ := both_eq.1 h
          have ⟨h9, h10⟩ := chain_check 0 0 false xs h4
          exact ⟨by simp [h3, h9], .cons (by decide) (h10 _ 41 true (low_symbol hs))⟩
theorem table_check (xs : Items) (h : checks xs .table = true) :
    Wording.tabular xs = true ∧ Low (Wording.table xs) := by
  match xs with
  | .cons (.list ns) (.cons rows .nil) =>
    have h : both (checks ns (.chain 0 0 false)) (ascii rows) = true := h
    have ⟨h1, h2⟩ := both_eq.1 h
    have ⟨h3, h4⟩ := chain_check 0 0 false ns h1
    rw [Wording.tabular, Wording.table]
    exact ⟨h3, .append (by unfold Low; decide) ((h4 _ 93 true low_comma_square).append
      (low_comma_round.1.append ((low_json true rows h2).append (.cons (by decide) .nil))))⟩
  | .nil | .cons (.word _) _ | .cons (.int _) _ | .cons (.bool _) _ | .cons (.object _) _
  | .cons (.list _) .nil | .cons (.list _) (.cons _ (.cons _ _)) => cases h
theorem chain_check (a b : Nat) (c : Bool) (xs : Items) (h : checks xs (.chain a b c) = true) :
    Wording.plains xs = true ∧
      ∀ sep close first, LowMarks sep close → Low (Wording.chain sep close first xs) := by
  match xs with
  | .nil =>
    exact ⟨by rw [Wording.plains], fun _ _ _ hm => by
      rw [Wording.chain]; exact .cons hm.2 .nil⟩
  | .cons x xs =>
    have ⟨h1, h2⟩ : check x false = true ∧ checks xs (.chain a b c) = true := both_eq.1 h
    have ⟨h3, h4⟩ := check_eq x h1
    have ⟨h5, h6⟩ := chain_check a b c xs h2
    refine ⟨by rw [Wording.plains, h3, h5]; rfl, fun sep close first hm => ?_⟩
    rw [Wording.chain]
    exact (low_first first hm.1).append (h4.append (h6 sep close false hm))
end

noncomputable def endCheck (d : Data) : Bool :=
  match d with
  | .int _ => true
  | .word w => both (Nat.beq (Nat.mod w 256) 36) (every plainLetter (Nat.div w 256))
  | _ => false

noncomputable def valuesCheck (d : Data) : Bool :=
  match d with
  | .list xs => asciiItems xs
  | .object (.cons n (.list (.cons a (.cons b .nil))) .nil) =>
    both (Nat.beq n w!"range") (both (endCheck a) (endCheck b))
  | _ => false

noncomputable def domainsCheck (ds : Fields) : Bool :=
  Fields.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Unit)
    (motive_3 := fun _ => Bool) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) () (fun _ _ _ _ => ()) true
    (fun n d _ _ ds => both (isName n) (both (valuesCheck d) ds)) ds

noncomputable def namesCheck (ns : Items) : Bool :=
  Items.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Bool)
    (motive_3 := fun _ => Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) true
    (fun x _ _ ns => match x with
      | .word n => both (isName n) ns
      | _ => false) () (fun _ _ _ _ _ => ()) ns

noncomputable def universesCheck (us : Fields) : Bool :=
  Fields.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Unit)
    (motive_3 := fun _ => Bool) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) () (fun _ _ _ _ => ()) true
    (fun n d _ _ us => both (isName n) (both (ascii d) us)) us

noncomputable def variablesCheck (vs : Items) : Bool :=
  Items.rec (motive_1 := fun _ => Unit) (motive_2 := fun _ => Bool)
    (motive_3 := fun _ => Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) true
    (fun x _ _ vs => match x with
      | .list (.cons (.word n) xs) => both (isName n) (both (namesCheck xs) vs)
      | _ => false) () (fun _ _ _ _ _ => ()) vs

noncomputable def scopeCheck (o : Scope) (rule : Data) : Bool :=
  match o with
  | .integer => true
  | .ratio => true
  | .observe o => check o false
  | .result => Option.rec false (fun t => every (fun c => Nat.blt c 128) t) (line rule)
  | .named ds => domainsCheck ds
  | .integers ns => namesCheck ns
  | .booleans ns => namesCheck ns
  | .sets us vs => both (universesCheck us) (variablesCheck vs)

noncomputable def requestCheck (r : Request) : Bool :=
  match r with
  | .min c => check c false
  | .max c => check c false
  | .prove c => check c false
  | _ => true

/-- The conditions of `Wording.plainStatement`, and ASCII letters throughout. -/
noncomputable def statementCheck (q : Statement) : Bool :=
  both (scopeCheck q.scope q.rule) (both (check q.rule false) (requestCheck q.request))

theorem end_check {d : Data} (h : endCheck d = true) :
    Wording.plainEnd d = true ∧ Low (Wording.endpoint d) := by
  match d with
  | .int i => exact ⟨rfl, low_number i⟩
  | .word w =>
    have ⟨h1, h2⟩ := both_eq.1 h
    rw [every_eq, List.all_eq_true] at h2
    have h36 : w % 256 = 36 := Nat.eq_of_beq_eq_true h1
    refine ⟨?_, ?_⟩
    · simp only [Wording.plainEnd, Bool.and_eq_true, Wording.all, List.all_eq_true]
      exact ⟨h1, fun c hc => (plainLetter_eq c (h2 c hc)).1⟩
    · rw [Wording.endpoint, Word.bytes_eq]
      split
      · exact .nil
      · exact .cons (by omega) fun c hc => (plainLetter_eq c (h2 c hc)).2
  | .bool _ | .list _ | .object _ => cases h

theorem values_check {d : Data} (h : valuesCheck d = true) :
    Wording.plainValues d = true ∧ Low (Wording.values d) := by
  match d with
  | .list xs => exact ⟨rfl, low_json true (.list xs) h⟩
  | .object (.cons n (.list (.cons a (.cons b .nil))) .nil) =>
    have ⟨h0, h12⟩ := both_eq.1 h
    have ⟨h1, h2⟩ := both_eq.1 h12
    have ha := end_check h1
    have hb := end_check h2
    refine ⟨by simp [Wording.plainValues, h0, ha.1, hb.1], ?_⟩
    rw [Wording.values]
    exact ha.2.append (.append (by unfold Low; decide) hb.2)
  | .word _ | .int _ | .bool _ | .object .nil | .object (.cons _ (.word _) _)
  | .object (.cons _ (.int _) _) | .object (.cons _ (.bool _) _) | .object (.cons _ (.object _) _)
  | .object (.cons _ (.list .nil) _) | .object (.cons _ (.list (.cons _ .nil)) _)
  | .object (.cons _ (.list (.cons _ (.cons _ (.cons _ _)))) _)
  | .object (.cons _ (.list (.cons _ (.cons _ .nil))) (.cons _ _ _)) => cases h

theorem domains_check (ds : Fields) (h : domainsCheck ds = true) :
    Wording.plainDomains ds = true ∧ Low (Wording.domains ds) := by
  match ds with
  | .nil => exact ⟨rfl, .nil⟩
  | .cons n d ds =>
    have ⟨h0, h12⟩ : isName n = true ∧ both (valuesCheck d) (domainsCheck ds) = true :=
      both_eq.1 h
    have ⟨h1, h2⟩ := both_eq.1 h12
    have ⟨_, hn, ln⟩ := isName_eq h0
    have hd := values_check h1
    have hs := domains_check ds h2
    refine ⟨by rw [Wording.plainDomains, hn, hd.1, hs.1]; rfl, ?_⟩
    rw [Wording.domains]
    exact .append (by unfold Low; decide) (ln.append (.append (by unfold Low; decide)
      (hd.2.append (.append (by unfold Low; decide) hs.2))))

theorem names_check {kind : Nat} (hk : Low (Word.bytes kind)) (ns : Items)
    (h : namesCheck ns = true) :
    Wording.plainNames ns = true ∧ Low (Wording.names kind ns) := by
  match ns with
  | .nil => exact ⟨rfl, .nil⟩
  | .cons (.word n) ns =>
    have ⟨h0, h1⟩ : isName n = true ∧ namesCheck ns = true := both_eq.1 h
    have ⟨hz, hn, ln⟩ := isName_eq h0
    have hs := names_check hk ns h1
    refine ⟨by rw [Wording.plainNames, hz, hn, hs.1]; rfl, ?_⟩
    rw [Wording.names]
    exact .append (by unfold Low; decide) (ln.append (hk.append hs.2))
  | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ => cases h

theorem axes_check (first : Bool) (ns : Items) (h : namesCheck ns = true) :
    Low (Wording.axes first ns) := by
  match ns with
  | .nil => exact (by unfold Low; decide : Low t!".\n")
  | .cons (.word n) ns =>
    have ⟨h0, h1⟩ : isName n = true ∧ namesCheck ns = true := both_eq.1 h
    rw [Wording.axes]
    exact (low_first first (by unfold Low; decide)).append
      ((isName_eq h0).2.2.append (axes_check false ns h1))
  | .cons (.int _) _ | .cons (.bool _) _ | .cons (.list _) _ | .cons (.object _) _ => cases h

theorem universes_check (us : Fields) (h : universesCheck us = true) :
    Wording.plainUniverses us = true ∧ Low (Wording.universes us) := by
  match us with
  | .nil => exact ⟨rfl, .nil⟩
  | .cons n d us =>
    have ⟨h0, h12⟩ : isName n = true ∧ both (ascii d) (universesCheck us) = true := both_eq.1 h
    have ⟨h1, h2⟩ := both_eq.1 h12
    have ⟨_, hn, ln⟩ := isName_eq h0
    have hs := universes_check us h2
    refine ⟨by rw [Wording.plainUniverses, hn, hs.1]; rfl, ?_⟩
    rw [Wording.universes]
    exact .append (by unfold Low; decide) (ln.append (.append (by unfold Low; decide)
      ((low_json true d h1).append (.append (by unfold Low; decide) hs.2))))

theorem variables_check (vs : Items) (h : variablesCheck vs = true) :
    Wording.plainVariables vs = true ∧ Low (Wording.variables vs) := by
  match vs with
  | .nil => exact ⟨rfl, .nil⟩
  | .cons (.list (.cons (.word n) xs)) vs =>
    have ⟨h0, h12⟩ : isName n = true ∧ both (namesCheck xs) (variablesCheck vs) = true :=
      both_eq.1 h
    have ⟨h1, h2⟩ := both_eq.1 h12
    have ⟨_, hn, ln⟩ := isName_eq h0
    have hx := (names_check (kind := 0) .nil xs h1).1
    have hs := variables_check vs h2
    refine ⟨by rw [Wording.plainVariables, hn, hx, hs.1]; rfl, ?_⟩
    rw [Wording.variables]
    exact .append (by unfold Low; decide) (ln.append (.append (by unfold Low; decide)
      ((axes_check true xs h1).append hs.2)))
  | .cons (.word _) _ | .cons (.int _) _ | .cons (.bool _) _ | .cons (.object _) _
  | .cons (.list .nil) _ | .cons (.list (.cons (.int _) _)) _ | .cons (.list (.cons (.bool _) _)) _
  | .cons (.list (.cons (.list _) _)) _ | .cons (.list (.cons (.object _) _)) _ => cases h

theorem scope_check (o : Scope) (rule : Data) (h : scopeCheck o rule = true) :
    Wording.plainScope o rule = true ∧ Low (Wording.lines o rule) := by
  match o with
  | .integer => exact ⟨rfl, (by unfold Low; decide : Low t!"Let $x be any integer.\n")⟩
  | .ratio => exact ⟨rfl, (by unfold Low; decide : Low
      t!"Let $x be any rational number. An equation with an undefined quotient is false.\n")⟩
  | .observe o =>
    have := check_eq o h
    exact ⟨this.1, .append (by unfold Low; decide +kernel) (.append (by unfold Low; decide)
      (this.2.append (by unfold Low; decide)))⟩
  | .result =>
    have h : (Option.rec false (fun t => every (fun c => Nat.blt c 128) t) (line rule) : Bool) =
      true := h
    rw [line_eq] at h
    cases ho : Wording.line rule with
    | none => rw [ho] at h; cases h
    | some t =>
      rw [ho] at h
      have h : every (fun c => Nat.blt c 128) t = true := h
      rw [every_eq, List.all_eq_true] at h
      refine ⟨by rw [Wording.plainScope, ho]; rfl, ?_⟩
      rw [Wording.lines, Wording.opening, ho, Option.getD_some]
      exact .append (fun c hc => by simpa [Nat.blt_eq] using h c hc) (.cons (by decide) .nil)
  | .named ds =>
    have := domains_check ds h
    exact ⟨this.1, .append (by unfold Low; decide) this.2⟩
  | .integers ns =>
    have := names_check (kind := w!" be any integer.\n") (by unfold Low; decide) ns h
    exact ⟨this.1, .append (by unfold Low; decide) this.2⟩
  | .booleans ns =>
    have := names_check (kind := w!" be a bit.\n") (by unfold Low; decide) ns h
    exact ⟨this.1, .append (by unfold Low; decide) this.2⟩
  | .sets us vs =>
    have ⟨h1, h2⟩ := both_eq.1 h
    have h1 := universes_check us h1
    have h2 := variables_check vs h2
    exact ⟨by rw [Wording.plainScope, h1.1, h2.1]; rfl,
      .append (by unfold Low; decide) (h1.2.append h2.2)⟩

theorem request_check (r : Request) (h : requestCheck r = true) :
    Wording.plainRequest r = true ∧ Low (Wording.request r) := by
  match r with
  | .one | .unique | .all | .count | .classify => exact ⟨rfl, by unfold Low; decide +kernel⟩
  | .min c | .max c | .prove c =>
    have := check_eq c h
    exact ⟨this.1, .append (by unfold Low; decide) (this.2.append (by unfold Low; decide))⟩

/-- Enough for the kernel to know what an English statement says. -/
theorem read_wording {s : String} {q : Statement} (h : s = String.ofList (statement q))
    (hq : statementCheck q = true) : Wording.read s = some q := by
  have ⟨h1, h23⟩ := both_eq.1 hq
  have ⟨h2, h3⟩ := both_eq.1 h23
  have h1 := scope_check q.scope q.rule h1
  have h2 := check_eq q.rule h2
  have h3 := request_check q.request h3
  refine Wording.read_write q (by rw [Wording.plainStatement, h1.1, h2.1, h3.1]; rfl) s ?_
  rw [h, statement_eq]
  refine codes_chars ?_
  rw [Wording.write]
  exact h1.2.append (.append (by unfold Low; decide) (h2.2.append (.append
    (by unfold Low; decide) h3.2)))
end Problema.Print

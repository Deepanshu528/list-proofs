/-!
# Lists from scratch

We define our own list type instead of using Lean's `List`, so that every
lemma has to be proved by hand (Lean's library would otherwise prove them for
us via `simp`).

Main results:
* `append_assoc`   : appending is associative
* `length_append`  : length of an append is the sum of the lengths
* `reverse_reverse`: reversing twice gives back the original list
* `map_comp`       : mapping `f` then `g` is mapping `g ∘ f`
* `rev_eq_reverse` : a fast, accumulator-based reverse agrees with the simple one
-/

namespace ListProofs

inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α
  deriving Repr

namespace MyList

variable {α β γ : Type}

def append : MyList α → MyList α → MyList α
  | nil, ys => ys
  | cons x xs, ys => cons x (append xs ys)

def length : MyList α → Nat
  | nil => 0
  | cons _ xs => length xs + 1

/-- Simple but slow (quadratic) reverse. -/
def reverse : MyList α → MyList α
  | nil => nil
  | cons x xs => append (reverse xs) (cons x nil)

def map (f : α → β) : MyList α → MyList β
  | nil => nil
  | cons x xs => cons (f x) (map f xs)

/-- Helper for the fast reverse: moves elements of the first list onto `acc`. -/
def revAux : MyList α → MyList α → MyList α
  | nil, acc => acc
  | cons x xs, acc => revAux xs (cons x acc)

/-- Fast (linear) reverse. -/
def rev (xs : MyList α) : MyList α := revAux xs nil

-- A small example to try in the editor.
def sample : MyList Nat := cons 1 (cons 2 (cons 3 nil))
#eval reverse sample
#eval rev sample

/-! ## Append -/

theorem nil_append (xs : MyList α) : append nil xs = xs := rfl

theorem append_nil (xs : MyList α) : append xs nil = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [append, ih]

theorem append_assoc (xs ys zs : MyList α) :
    append (append xs ys) zs = append xs (append ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [append, ih]

theorem length_append (xs ys : MyList α) :
    length (append xs ys) = length xs + length ys := by
  induction xs with
  | nil => simp only [append, length, Nat.zero_add]
  | cons x xs ih =>
    simp only [append, length, ih]
    omega

/-! ## Reverse -/

theorem reverse_append (xs ys : MyList α) :
    reverse (append xs ys) = append (reverse ys) (reverse xs) := by
  induction xs with
  | nil => simp only [append, reverse, append_nil]
  | cons x xs ih => simp only [append, reverse, ih, append_assoc]

theorem reverse_reverse (xs : MyList α) : reverse (reverse xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reverse, reverse_append, ih, append]

theorem length_reverse (xs : MyList α) : length (reverse xs) = length xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reverse, length_append, ih, length]

/-! ## Map -/

theorem map_append (f : α → β) (xs ys : MyList α) :
    map f (append xs ys) = append (map f xs) (map f ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [append, map, ih]

theorem length_map (f : α → β) (xs : MyList α) : length (map f xs) = length xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map, length, ih]

theorem map_comp (f : α → β) (g : β → γ) (xs : MyList α) :
    map g (map f xs) = map (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map, ih]

theorem map_reverse (f : α → β) (xs : MyList α) :
    map f (reverse xs) = reverse (map f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reverse, map_append, ih, map]

/-! ## Fast reverse equals simple reverse

The key step is a *generalized* statement about `revAux` with an arbitrary
accumulator. Proving `rev xs = reverse xs` directly by induction fails, because
the induction hypothesis would only talk about the accumulator `nil`.
-/

theorem revAux_eq (xs acc : MyList α) : revAux xs acc = append (reverse xs) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [revAux, ih, reverse, append_assoc, append]

theorem rev_eq_reverse (xs : MyList α) : rev xs = reverse xs := by
  simp only [rev, revAux_eq, append_nil]

end MyList
end ListProofs

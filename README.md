# list-proofs: induction on naturals and lists in Lean 4

Level: **beginner** (project 1 of 3 in a Lean 4 learning series)

> **About this repository.** Created in December 2026 as study material.
> The code and explanations were written with AI assistance (Claude).
> I am working through it to learn Lean 4; it does not represent earlier
> Lean experience.

## What is proved

We define natural-number functions and our own list type, `MyList`, from
scratch, so no lemma comes for free from Lean's library.

| File | Theorem | Statement |
|---|---|---|
| `ListProofs/Nat.lean` | `two_mul_sumTo` | `2 * (0 + 1 + … + n) = n * (n + 1)` |
| | `double_eq_add` | `double n = n + n` |
| | `isEven_double` | `double n` is always even |
| `ListProofs/MyList.lean` | `append_assoc` | `(xs ++ ys) ++ zs = xs ++ (ys ++ zs)` |
| | `length_append` | `length (xs ++ ys) = length xs + length ys` |
| | `reverse_reverse` | `reverse (reverse xs) = xs` |
| | `map_comp`, `map_reverse` | `map` commutes with composition and reverse |
| | `rev_eq_reverse` | the fast accumulator-based reverse equals the simple one |

All proofs compile with no `sorry`.

## Ideas to study here

1. **Structural induction** with `induction xs with | nil => … | cons x xs ih => …`.
2. **Using earlier lemmas.** `reverse_reverse` needs `reverse_append`, which needs
   `append_assoc` and `append_nil`. Most of the work is finding the right helper lemma.
3. **Generalizing before induction.** `rev xs = reverse xs` can't be proved by
   induction directly. The fix is to prove a stronger statement about any
   accumulator (`revAux_eq`), using `induction xs generalizing acc`.
4. **Tactics used:** `rfl`, `simp only [...]`, `rw [...]`, `omega` (linear arithmetic).

## Setup

1. Install Lean with elan: <https://lean-lang.org/install/>.
   The VS Code extension "Lean 4" is recommended.
2. Clone and build:
   ```
   git clone https://github.com/Deepanshu528/list-proofs.git
   cd list-proofs
   lake build
   ```
   The right Lean version (`v4.36.0`, see `lean-toolchain`) is downloaded
   automatically. There are no other dependencies (no Mathlib).
3. Open the `.lean` files in VS Code to step through the proofs. Put the cursor
   after a tactic to see the goal in the Infoview panel.

**Windows note:** if the build fails with `failed to create file`, the folder
path is too long. Clone into a short path such as `C:\lean\list-proofs`.

### Checking there is no `sorry`

```
lake env lean AxiomCheck.lean
```
This prints the axioms each main theorem depends on. A proof that used `sorry`
would list `sorryAx`. Here you will see only Lean's standard axioms (`propext`)
or none at all.

## Exercises

- Prove `length (rev xs) = length xs` in two ways: directly, and from `rev_eq_reverse`.
- Define `MyList.sum : MyList Nat → Nat` and prove `sum (append xs ys) = sum xs + sum ys`.
- Prove `map f (rev xs) = rev (map f xs)`.

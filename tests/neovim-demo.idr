module Demo

||| A documented function used by the editor smoke test.
bump : Nat -> Nat
bump input = S input

unicode : Nat -> (String, Nat)
unicode value = ("😀", bump value)

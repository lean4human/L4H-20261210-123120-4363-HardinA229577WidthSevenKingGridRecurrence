# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A229577 recurrence for one-defect four-colourings of an n × 7 king grid

## Original statement

    For a positive integer $n$, let $a(n)$ count colourings of an $n\times 7$ rectangular array with colours in $\{0,1,2,3\}$. Join each pair of neighbouring cells horizontally, vertically or along either diagonal, and count each resulting bond once. A colouring contributes if exactly one bond is monochromatic and the colours first appear in increasing order when the cells are read row by row, from left to right in each row.
    
    Does the empirical recurrence in OEIS A229577 hold for every integer $n>7$?
    $$
    a(n)=6a(n-1)-13a(n-2)+12a(n-3)-4a(n-4).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, entry A229577 (26 September 2013), NAME, OFFSET and the first item in FORMULA. The recurrence is unsigned and marked “Empirical”. Bibkey hardin2013a229577.

## Definitions and assumptions

    The rectangle has free boundaries in both directions. Unused colours are allowed. The first-appearance convention means that each smaller colour has already appeared when a larger colour is encountered. Cell positions are fixed. The recurrence compares the counts as integers.

# Finite starts for open-window matching
This snapshot extracts five reductions from [Svyable's Erdős #650 development](https://github.com/Svyable/erdos-650/tree/b05569d6d6c0f7057d0b8ef43d180f715ca4056a/palomar-finite-starts), including the four reductions proposed in [Formal Conjectures #10636](https://github.com/google-deepmind/formal-conjectures/pull/10636). It is not a solution to the original problem or an extremal theorem for the open-3N variant.

For integral window width, a matching at the floor of a real start remains a valid matching at that real start. Translation then reduces the integer starts to one period: any positive common multiple of the labels works, including their least common multiple when the labels are positive. These two observations give a finite-start reformulation of the original width-2N extremal function for each fixed label set.

The fifth theorem reduces the test set further. At an integer start after 1 where no label divides the start, no usable multiple exits when moving from the previous start. A matching at that previous start survives, even if new multiples enter. Thus checking the initial start and the departure events suffices. The right endpoint remains strict throughout.

`Challenge.lean` gives the statements and shared definitions; `Solution.lean` proves all five theorems independently of Challenge. The action replays the exact head, audits the named declarations, and attempts the sandboxed comparison. The checked-in comparator configuration is the submission surface. No registry approval or external review is claimed.

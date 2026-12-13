[←← Root](../README.md) | [← Previous](05-bm4-lower-calculus.md) | [English](06-bm4-lower-machine.md) | [Japanese](../ja/06-bm4-lower-machine.md) | [Next →](07-bm4-upper-order.md)

# 6. BM4 lower bound 2: the machine and BM4 descent

Prerequisites

| Chapter | Terms used here |
|---|---|
| [1 BM4](01-bm4.md) | parent, ancestor $`\prec_k`$, expansion, bad root, copy $`B_q`$, seed $`E_h`$ |
| [3 Well-ordering of BM4](03-bm4-wo.md) | position $`B_q[l]`$ in a copy, Lemma 2, Lemma 3, Theorem 2, the BM4 order |
| [4 Main theorem and the shape of the proof](04-main.md) | Theorem 2, Lemma 2 (least element) |
| [5 BM4 lower bound 1](05-bm4-lower-calculus.md) | type, row, Property 2, program, value, command, depth, token, mark, oracle, challenger, $`V`$, $`c_D`$ |

This chapter defines a machine that runs the program $`c_D`$ of [chapter 5](05-bm4-lower-calculus.md#55-the-challenger). A state of the machine holds a BM4 array. At each step the array strictly decreases in the [BM4 order](03-bm4-wo.md#37-the-bm4-order-and-the-ordinal-of-bm4) (Theorem 1 of section 6.3). From this we prove [Theorem 2 of chapter 4](04-main.md#43-shape-of-the-bm4-lower-bound) (section 6.5).

Below, $`\lt`$ is the BM4 order, and $`\le`$ means "equal or $`\lt`$". Let $`H := V + 1`$.

## 6.1 Worlds and the heap

**Definition 1 (worlds).** A **world** is a triple of a [generated array](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation) $`M`$, a map $`\ell`$ from columns to their addresses, and an **active column** $`a \lt |M|`$.

A value created by the machine is called a **record**. A record is placed on a column of $`M`$. A record has a column $`c`$, an address $`\ell(c)`$, a sequence of captured values, a saved [depth](05-bm4-lower-calculus.md#53-programs-and-values), and a body program.

**Definition 2 (valid placement).**

- If a record captures a value of [type](05-bm4-lower-calculus.md#52-types-and-rows) $`u`$, then the column of that value is a $`\mathrm{row}(u)`$-[ancestor](01-bm4.md#12-parents-and-ancestors) of $`c`$.
- For a variable of type $`t`$ in the context of the current program, the column of its value is a $`\mathrm{row}(t)`$-ancestor of the active column $`a`$.
- A **fuel chain** is a sequence of columns $`m_0 \lt \cdots \lt m_{d-1}`$ such that $`m_i \prec_H m_j`$ whenever $`i \lt j`$, and $`m_i \prec_H a`$ for all $`i`$. Each record also has a fuel chain whose length is its saved depth.

The rows of types are at most $`V`$, so row $`H = V+1`$ is used only for fuel chains. References to values are represented as BM4 ancestor relations.

**Definition 3 (states).** A **state** consists of a world, a context $`\Gamma`$, a program of depth $`d`$, the values of the variables of the context, an amount of fuel (at least $`d`$), a table of set names, and the next address. We assume that Definition 2 holds.

## 6.2 Geometry of calls

**Definition 4 (truncation and pivot).**

- $`M \upharpoonright a`$ is the array obtained from $`M`$ by removing the columns after column $`a`$. It is the result of $`|M| - a - 1`$ [expansions](01-bm4.md#13-expansion) of $`M`$ by $`[0]`$, so $`M \upharpoonright a \le M`$. The [parents](01-bm4.md#12-parents-and-ancestors) of the columns at or before $`a`$ do not change.
- Column $`b`$ is the **pivot** of $`a`$ in row $`r`$ if $`\mathrm{par}_r(a) = b`$ and $`a`$ has no parent in any row above $`r`$. In this case, the $`m_0`$ of the last column $`a`$ of $`M \upharpoonright a`$ is $`r`$, and the [bad root](01-bm4.md#13-expansion) is $`b`$.

**Definition 5 (call expansion).** When $`b`$ is the pivot of $`a`$ in row $`r`$, the call expansion with depth $`e`$ is $`M' := (M \upharpoonright a)[e+2]`$. The new active column is $`B_1[0]`$, and its position is $`b + (a - b) = a`$. The labels are inherited from the original columns of the copies.

**Lemma 1 (calls decrease).** $`M' \lt M`$.

**Proof.** Since $`|M'| = b + (e+3)(a-b) \gt a + 1 = |M \upharpoonright a|`$, we have $`M' \ne M \upharpoonright a`$. Hence $`M' \lt M \upharpoonright a \le M`$. $`\square`$

**Lemma 2 (what calls preserve).** In the situation of Definition 5, the following hold.

1. The labels and parents of the columns before column $`a`$ do not change.
2. **Arguments**: If $`k \lt r`$ and $`i \prec_k a`$ in $`M`$, then $`i \prec_k a`$ also in $`M'`$.
3. **Capture**: For all $`k`$, if $`i \prec_k b`$ in $`M`$, then $`i \prec_k a`$ in $`M'`$.

**Proof.** For 3, apply part 1 of [Lemma 2 of chapter 3](03-bm4-wo.md#32-ancestry-between-copies) with $`l = 0`$. We have $`B_0[0] = b`$ and $`B_1[0] = a`$. For 2, we split cases by the position of $`i`$.

- If $`b \le i \lt a`$, then $`i = B_0[l]`$. By part 3 of [Lemma 2 of chapter 3](03-bm4-wo.md#32-ancestry-between-copies) (with $`n = 1`$), $`B_0[l] \prec_k B_1[0]`$.
- If $`i \lt b`$, then $`b \prec_k a`$ because $`k \lt r`$. The $`k`$-ancestors of $`a`$ form one chain, so $`i \prec_k b`$. Apply 3. $`\square`$

When a value of type $`t`$ is called, we expand in row $`r = \mathrm{row}(t)`$. By [Property 2 of chapter 5](05-bm4-lower-calculus.md#52-types-and-rows), the rows of the arguments are smaller than $`r`$. Hence, by part 2 of Lemma 2, the arguments are visible from the new active column. The values captured by the called value and the fuel chain saved by it are ancestors of $`b`$. So, by part 3 of Lemma 2, they are visible from the new active column.

**Lemma 3 (routes).** Suppose that $`b \prec_r a`$ in $`M`$. By performing call expansions some number of times, we can move to a world $`W`$ that satisfies the following. The array of $`W`$ is smaller than $`M`$, and its active column is the same $`a`$. In $`W`$, $`b`$ is the pivot of $`a`$ in row $`r`$, and the ancestor relations to $`a`$ in rows below $`r`$ are preserved.

**Proof sketch.** Let $`r'`$ be the highest row in which $`a`$ has a parent. Then $`r' \ge r`$. If $`r' = r`$ and the pivot is $`b`$, we are done. Otherwise, we perform a call expansion with depth 0 at the pivot in row $`r'`$. The edge $`b \prec_r a`$ is preserved by part 2 of Lemma 2 if $`r' \gt r`$. It is preserved by part 3 of Lemma 2 if $`r' = r`$, because then $`b`$ lies before the pivot. At each stage the array decreases (Lemma 1). The BM4 order is well-founded ([Theorem 2 of chapter 3](03-bm4-wo.md#36-ordinal-labels)), so this repetition ends. $`\square`$

The definition of the machine itself uses the well-foundedness of BM4.

## 6.3 One step per command

**Definition 6 (fork).** Let the fuel chain be $`m_0, \ldots, m_d`$. A **fork** is the operation that opens $`s`$ new columns (**slots**) by using the last mark $`m_d`$. By Lemma 3 we make $`m_d`$ the pivot in row $`H`$, and we perform a call expansion with a sufficiently large index. The slots are the first columns of the copies $`B_1, B_2, \ldots`$.

- By [Lemma 3 of chapter 3](03-bm4-wo.md#32-ancestry-between-copies) (with $`u = v = 0`$), for $`k \lt H`$, a slot is a $`k`$-ancestor of the later slots and of the new active column.
- By Lemma 2, the values of the context variables (rows $`\lt H`$) and the rest of the chain $`m_0, \ldots, m_{d-1}`$ are reattached to every slot.

**Definition 7 (install).** To **install** a record in a slot means to remove the last column of the array (the expansion by $`[0]`$) and to give the column of the slot a new address.

**Theorem 1 (one-step descent).** For every state $`q`$, there is a world $`W`$ such that the array of $`W`$ is smaller than the array of $`q`$. For every answer to the current [command](05-bm4-lower-calculus.md#53-programs-and-values), the world of the next state is $`W`$. The answers are as follows: any number for $`\mathtt{first}`$, any $`y`$ that satisfies $`R(y, x)`$ for $`\mathtt{next}\ R\ x`$, and only one answer for the other commands.

**Proof sketch.** For each command, we perform the operation in the following table.

| Command | Operation on the array | Next fuel |
|---|---|---|
| $`\mathtt{call}`$ | after the route of Lemma 3, a call expansion in the row of the called value, with the depth $`e`$ saved by that value | $`e`$ |
| $`\mathtt{alloc}`$, $`\mathtt{pack}`$ | a fork that opens one slot, and an install operation | decreases by 1 |
| $`\mathtt{fresh}`$ | the same. The record is a mark, and column $`i`$ is given the name $`\nu(i+1)`$ | decreases by 1 |
| $`\mathtt{allocBatch}`$ | one fork that opens $`n`$ slots, and $`n`$ install operations | depth of the body |
| $`\mathtt{unpack}`$ | making the column of the mark the pivot in row $`r+2`$, and an expansion with index 3 | 0 |
| $`\mathtt{first}`$, $`\mathtt{next}`$ | a fork that opens one slot, and an install operation for the receipt token | depth of the rest |

A fork decreases the array by Lemma 1. An install operation decreases the array because it removes one column. For $`\mathtt{first}`$ and $`\mathtt{next}`$, the world is determined before the answer is known. $`\square`$

In $`\mathtt{unpack}`$, the interval from the mark to the active column is copied. The copy of the column of the [token](05-bm4-lower-calculus.md#53-programs-and-values) becomes the new active column. The value captured by the token (the value of $`\Theta(n)`$) is moved into the copy. The records in the copy are reassigned to the set names in the copy. The parameters of $`\Theta`$ are names of columns before the mark, so $`\Theta`$ does not change under the reassignment.

The following properties are preserved at each step.

- The placement of Definition 2, and fuel $`\ge`$ depth.
- The numbers of the tokens of the name $`P`$ are all past answers of the [oracle](05-bm4-lower-calculus.md#53-programs-and-values).

## 6.4 The initial state

**Definition 8 (the initial state).** The initial state $`q_0`$ is the following.

- The array $`E_{V+3}[V+2]`$, all labels $`0`$, and the active column $`V+1`$.
- The fuel chain is the columns $`0, \ldots, V`$, the fuel is $`V+1`$, the program is $`c_D`$, and the context is empty.

$`E_{h+1}[n]`$ is $`(0^h)(1^h)\cdots(n^h)`$ ($`n+1`$ constant columns of height $`h`$). If $`i \lt j`$, then $`i \prec_k j`$ for all $`k \lt h`$.

**Example 1.** When $`V = 0`$, the array is $`E_3[2] = (0,0)(1,1)(2,2)`$. The active column is 1, and the fuel chain is column 0 (row $`H = 1`$). The last column 2 is spare room for the slot of the first fork. We computed $`E_3[2]`$ by hand from [Definition 4 of chapter 1](01-bm4.md#13-expansion). We have $`E_3 = (0,0,0)(1,1,1)`$ and $`m_0 = 2`$, the bad root is column 0, and $`\Delta = (1, 1)`$. Hence $`B_q = (q, q, 0)`$, and the bottom row is removed by $`\mathrm{trim}`$.

**Property 1.** $`E_{V+3}[V+2] \lt E_{V+3}`$.

**Proof.** The left side has height $`V+2`$, and the right side has height $`V+3`$. So the two are different. $`\square`$

## 6.5 Ranking and embedding

Let $`R := \prec_\varphi`$. For an execution $`\rho`$, we write $`\mathrm{rep}(\rho)`$ for the sequence of its oracle answers. A sequence of numbers $`(x_0, x_1, \ldots, x_m)`$ is a **descending sequence** if $`R(x_i, x_{i+1})`$ for $`i \lt m`$.

**Definition 9 (ranking).** Let $`\mathrm{reach}(x, N)`$ mean that there exist a descending sequence $`(x, x_1, \ldots, x_m)`$, an execution $`\rho`$ from $`q_0`$, and a state $`q`$ that satisfy the following.

- $`\rho`$ is an execution from $`q_0`$ to $`q`$, and every number in $`\mathrm{rep}(\rho)`$ lies in $`\{x, x_1, \ldots, x_m\}`$.
- The array of $`q`$ is $`N`$.

Let $`f(x)`$ be the least $`N`$ in the BM4 order such that $`\mathrm{reach}(x, N)`$ holds.

The least one exists by [Lemma 2 of chapter 4](04-main.md#42-preliminaries-on-bm4). There is an array that satisfies $`\mathrm{reach}(x, \cdot)`$. The first command of $`c_D`$ is $`\mathtt{alloc}`$, and such an array is obtained by one step that uses no answer. Every $`f(x)`$ is smaller than the array of $`q_0`$. By Property 1, it is smaller than $`E_{V+3}`$.

**Lemma 4.** If $`R(y, x)`$, then $`f(y) \lt f(x)`$.

**Proof.** Take a descending sequence $`(x, x_1, \ldots, x_m)`$, an execution $`\rho`$ and a state $`q`$ that give $`f(x)`$. The sequence $`(y, x, x_1, \ldots, x_m)`$ is also a descending sequence. For the command of $`q`$, we choose the following answer.

- $`\mathtt{first}`$: the answer $`y`$.
- $`\mathtt{next}\ R\ x'`$: $`x'`$ is a past answer of the oracle, so $`x' \in \{x, x_1, \ldots, x_m\}`$. If $`x' = x`$, the answer is $`y`$. If $`x' = x_i`$, the answer is the element one before $`x_i`$ in the sequence $`(y, x, x_1, \ldots, x_m)`$. Either answer satisfies $`R(\cdot, x')`$.
- Other commands: the unique answer.

The [challenger](05-bm4-lower-calculus.md#55-the-challenger) uses only $`\mathtt{first}`$ and $`\mathtt{next}`$ for the name $`P`$ and the relation $`R`$. By Theorem 1, the array $`N'`$ of the next state is smaller than $`f(x)`$. Every answer lies in $`\{y, x, x_1, \ldots, x_m\}`$. Hence $`\mathrm{reach}(y, N')`$ holds, and $`f(y) \le N' \lt f(x)`$. $`\square`$

**Theorem 2 ([Theorem 2 of chapter 4](04-main.md#43-shape-of-the-bm4-lower-bound)).** $`f`$ is injective, and for all $`x, y`$, $`x \prec_\varphi y \iff f(x) \lt f(y)`$.

**Proof.** "$`\Rightarrow`$" is Lemma 4. "$`\Leftarrow`$": suppose that $`f(x) \lt f(y)`$. If $`x = y`$, then $`f(x) \lt f(x)`$, which contradicts well-foundedness. If $`y \prec_\varphi x`$, then $`f(y) \lt f(x)`$, and by transitivity $`f(x) \lt f(x)`$. By condition 3 (trichotomy) of a [presentation](02-z2.md#25-the-minimum-principle-and-presentations), $`x \prec_\varphi y`$. Injectivity is shown by the same argument. $`\square`$

This proof does not use the transitivity of $`\prec_\varphi`$. The well-ordering of BM4 is used for taking a least element (the definition of $`f`$) and for the termination of routes (Lemma 3).

## Use in this repository

| Used in | Terms used |
|---|---|
| [4 Main theorem and the shape of the proof](04-main.md) | Theorem 2 |
| README "Shape of the proof" | Lemma 2, Theorem 1, Theorem 2 |

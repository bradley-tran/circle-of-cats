## Problem

There is a circle of n cats, including white cats, red cats, and green cats.
When two cats of different colors talk with each other, they both change to third color. If they have the same color, nothing happens.

On each step, the 1st cat talks with the 2nd cat, the 2nd cat talks with the 3rd cat,… and the nth cat talks with the 1st cat.

Given the original color of n cats, your task is to find the color of n cats after k steps.

## Input

First line : n and k (1 ≤ n ≤ 10^6, 1 ≤ k ≤ 10^9)
Second line : n characters, the i-th charater denotes color of the i-th cat at first state

## Output

n charaters denotes the color of n cats after k steps.

# Examples

## Input
```
3 1
GRR
```
## Output
```
RGR
```

## Input
```
5 4
WRWRW
```

## Output
```
GGGWG
```

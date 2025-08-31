 /*===============================================
  M.EIC037: Formal Methods For Critical Systems

  Project 2 

  Your name(s): 
  - Davide Teixeira (202109860)
  - Marco Vilas Boas (202108774)
  - Tomás Palma (202108880)
  ===============================================*/


/* Write your implementation here */

method swap(arr: array<int>, l: int, r: int)
  modifies arr
  requires 0 <= l < arr.Length
  requires 0 <= r < arr.Length
  ensures old(arr[l]) == arr[r]
  ensures old(arr[r]) == arr[l]
  ensures forall k :: 0 <= k < arr.Length &&  k != l && k != r ==> arr[k] == old(arr[k])
{
  var tmp := arr[l];
  arr[l] := arr[r];
  arr[r] := tmp;
}

method partition(arr: array<int>, l: int, r: int, x: int) returns (low: int, high: int)
  modifies arr
  requires 0 <= l < arr.Length
  requires 0 <= r <= arr.Length
  requires l < r

  ensures l - 1 <= low < high <= r
  ensures forall i :: l <= i <= low ==> arr[i] < x
  ensures forall i :: high <= i < r ==> arr[i] > x
  ensures forall i :: low < i < high ==> arr[i] == x
{
  low := l - 1; // arr from [l, low] will be < x
  high := r; // arr from [high, r) will be > x

  var i := l;
  while i < high
    invariant l - 1 <= low < i <= high <= r
    invariant forall k :: l <= k <= low ==> arr[k] < x
    invariant forall k :: high <= k < r ==> arr[k] > x
    invariant forall k :: low < k < i ==> arr[k] == x
  {
    if arr[i] < x {
      low := low + 1;
      swap(arr, low, i);
      i := i + 1;
    }
    else if arr[i] > x {
      high := high - 1;
      swap(arr, i, high);
    }
    else {
      i := i + 1;
    }
  }
}
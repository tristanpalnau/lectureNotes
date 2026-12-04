// #Sireum #Logika

//∀ ∃

import org.sireum._

//return the smallest element in list
def min(list: ZS): Z = {
    //contract?
    Contract(
        //otherwise list(0) line would crash
        Requires(list.size > 0),
        //no modifies, list isn't changing
        Ensures(
            //what I am returning is less than or equal to all elements
            All(0 until list.size) (k => (Res[Z] <= list(k))),
            //what I am returning IS an element in the sequence
            Exists(0 until list.size) (k => (Res[Z] == list(k)))
        )
    )

    var small: Z = list(0)
    var i: Z = 1
    
    while (i < list.size) {
        //invariant?
        Invariant(
            Modifies(i,small),
            //bound the loop counter
            i >= 1,
            i <= list.size,
            //don't need to say size doesn't change because sequence isn't modified
            
            //small is the smallest of the elements I've looked at so far
            All(0 until i) (k => (small <= list(k))),
            //small is an element I've looked at so far
            Exists(0 until i) (k => (small == list(k)))
        )

        if (list(i) < small) {
            small = list(i)
        }
        i = i + 1
    }

    return small
}

////////////// Calling code ///////////////////

var test: ZS = ZS(8,1,-1,10,9,2,0)
var testMin: Z = min(test)

//what should testMin be?
assert(testMin == -1)
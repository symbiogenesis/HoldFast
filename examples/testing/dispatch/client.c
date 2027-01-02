/* SPDX-License-Identifier: Apache-2.0 */

extern int deliver(_Bool allowed);

int main(void)
{
    holdfast_expect("offline", deliver(Send(0, 1)) == 0);
    holdfast_expect("waiting", deliver(Send(1, 0)) == 0);
    holdfast_expect("delivered-once", deliver(Send(1, 1)) == 1);
    return 0;
}
